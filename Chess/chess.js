'use strict';

// ─── Constants ────────────────────────────────────────────────────────────────

const PIECES = {
  wK: '♔', wQ: '♕', wR: '♖', wB: '♗', wN: '♘', wP: '♙',
  bK: '♚', bQ: '♛', bR: '♜', bB: '♝', bN: '♞', bP: '♟',
};

const INITIAL_BOARD = [
  ['bR','bN','bB','bQ','bK','bB','bN','bR'],
  ['bP','bP','bP','bP','bP','bP','bP','bP'],
  [null,null,null,null,null,null,null,null],
  [null,null,null,null,null,null,null,null],
  [null,null,null,null,null,null,null,null],
  [null,null,null,null,null,null,null,null],
  ['wP','wP','wP','wP','wP','wP','wP','wP'],
  ['wR','wN','wB','wQ','wK','wB','wN','wR'],
];

// ─── State ────────────────────────────────────────────────────────────────────

let board = [];
let turn = 'w';
let selected = null;      // {row, col}
let legalMoves = [];      // [{row, col, special}]
let history = [];         // stack of snapshots for undo
let lastMove = null;      // {from, to}
let capturedByWhite = [];
let capturedByBlack = [];
let enPassantTarget = null; // {row, col} square that can be captured en passant
let castlingRights = { wK: true, wQ: true, bK: true, bQ: true };
let gameOver = false;

// ─── DOM helpers ──────────────────────────────────────────────────────────────

const boardEl = document.getElementById('board');
const statusEl = document.getElementById('status');
const capturedWhiteEl = document.getElementById('captured-white');
const capturedBlackEl = document.getElementById('captured-black');
const promotionModal = document.getElementById('promotion-modal');
const promotionPiecesEl = document.getElementById('promotion-pieces');

function buildLabels() {
  const rankLabels = document.getElementById('rank-labels');
  const fileLabels = document.getElementById('file-labels');
  rankLabels.innerHTML = '';
  fileLabels.innerHTML = '';
  for (let r = 0; r < 8; r++) {
    const s = document.createElement('span');
    s.textContent = 8 - r;
    rankLabels.appendChild(s);
  }
  for (let c = 0; c < 8; c++) {
    const s = document.createElement('span');
    s.textContent = 'abcdefgh'[c];
    fileLabels.appendChild(s);
  }
}

// ─── Board logic helpers ───────────────────────────────────────────────────────

function cloneBoard(b) {
  return b.map(row => [...row]);
}

function color(piece) {
  return piece ? piece[0] : null;
}

function type(piece) {
  return piece ? piece[1] : null;
}

function opponent(c) {
  return c === 'w' ? 'b' : 'w';
}

function inBounds(r, c) {
  return r >= 0 && r < 8 && c >= 0 && c < 8;
}

// ─── Raw move generation (no check filtering) ─────────────────────────────────

function rawMoves(b, row, col, ep, castle) {
  const piece = b[row][col];
  if (!piece) return [];
  const c = color(piece);
  const t = type(piece);
  const moves = [];

  function push(r, c2, special) {
    if (inBounds(r, c2)) moves.push({ row: r, col: c2, special: special || null });
  }

  function slide(dr, dc) {
    let r = row + dr, c2 = col + dc;
    while (inBounds(r, c2)) {
      if (b[r][c2]) {
        if (color(b[r][c2]) !== c) push(r, c2, 'capture');
        break;
      }
      push(r, c2);
      r += dr; c2 += dc;
    }
  }

  switch (t) {
    case 'P': {
      const dir = c === 'w' ? -1 : 1;
      const startRow = c === 'w' ? 6 : 1;
      // Forward
      if (inBounds(row + dir, col) && !b[row + dir][col]) {
        push(row + dir, col, row + dir === 0 || row + dir === 7 ? 'promote' : null);
        // Double push
        if (row === startRow && !b[row + 2 * dir][col]) {
          push(row + 2 * dir, col, 'double-push');
        }
      }
      // Captures
      for (const dc of [-1, 1]) {
        const nr = row + dir, nc = col + dc;
        if (inBounds(nr, nc)) {
          if (b[nr][nc] && color(b[nr][nc]) !== c) {
            push(nr, nc, nr === 0 || nr === 7 ? 'promote' : 'capture');
          } else if (ep && ep.row === nr && ep.col === nc) {
            push(nr, nc, 'en-passant');
          }
        }
      }
      break;
    }
    case 'N': {
      const knightMoves = [[-2,-1],[-2,1],[-1,-2],[-1,2],[1,-2],[1,2],[2,-1],[2,1]];
      for (const [dr, dc] of knightMoves) {
        const nr = row + dr, nc = col + dc;
        if (inBounds(nr, nc)) {
          if (!b[nr][nc] || color(b[nr][nc]) !== c) push(nr, nc);
        }
      }
      break;
    }
    case 'B':
      for (const [dr, dc] of [[-1,-1],[-1,1],[1,-1],[1,1]]) slide(dr, dc);
      break;
    case 'R':
      for (const [dr, dc] of [[-1,0],[1,0],[0,-1],[0,1]]) slide(dr, dc);
      break;
    case 'Q':
      for (const [dr, dc] of [[-1,-1],[-1,1],[1,-1],[1,1],[-1,0],[1,0],[0,-1],[0,1]]) slide(dr, dc);
      break;
    case 'K': {
      const kingMoves = [[-1,-1],[-1,0],[-1,1],[0,-1],[0,1],[1,-1],[1,0],[1,1]];
      for (const [dr, dc] of kingMoves) {
        const nr = row + dr, nc = col + dc;
        if (inBounds(nr, nc) && color(b[nr][nc]) !== c) push(nr, nc);
      }
      // Castling
      if (castle) {
        const r = c === 'w' ? 7 : 0;
        if (row === r && col === 4) {
          // Kingside
          if (castle[c + 'K'] && !b[r][5] && !b[r][6] &&
              color(b[r][7]) === c && type(b[r][7]) === 'R') {
            push(r, 6, 'castle-k');
          }
          // Queenside
          if (castle[c + 'Q'] && !b[r][3] && !b[r][2] && !b[r][1] &&
              color(b[r][0]) === c && type(b[r][0]) === 'R') {
            push(r, 2, 'castle-q');
          }
        }
      }
      break;
    }
  }
  return moves;
}

// ─── Check detection ──────────────────────────────────────────────────────────

function isSquareAttacked(b, row, col, byColor) {
  for (let r = 0; r < 8; r++) {
    for (let c = 0; c < 8; c++) {
      if (color(b[r][c]) === byColor) {
        const moves = rawMoves(b, r, c, null, null);
        if (moves.some(m => m.row === row && m.col === col)) return true;
      }
    }
  }
  return false;
}

function findKing(b, c) {
  for (let r = 0; r < 8; r++)
    for (let cc = 0; cc < 8; cc++)
      if (b[r][cc] === c + 'K') return { row: r, col: cc };
  return null;
}

function isInCheck(b, c) {
  const king = findKing(b, c);
  if (!king) return false;
  return isSquareAttacked(b, king.row, king.col, opponent(c));
}

// ─── Legal move generation (filters out moves that leave king in check) ────────

function getLegalMoves(b, row, col, ep, castle) {
  const piece = b[row][col];
  if (!piece) return [];
  const c = color(piece);
  const raw = rawMoves(b, row, col, ep, castle);
  const legal = [];

  for (const move of raw) {
    const nb = cloneBoard(b);
    applyMoveToBoard(nb, row, col, move, ep);

    // For castling: king must not pass through check
    if (move.special === 'castle-k' || move.special === 'castle-q') {
      const passCol = move.special === 'castle-k' ? 5 : 3;
      const r = c === 'w' ? 7 : 0;
      if (isSquareAttacked(b, r, 4, opponent(c))) continue;  // king in check
      if (isSquareAttacked(nb, r, passCol, opponent(c))) continue; // passing through check
    }

    if (!isInCheck(nb, c)) legal.push(move);
  }
  return legal;
}

// ─── Apply move to board ───────────────────────────────────────────────────────

function applyMoveToBoard(b, fromRow, fromCol, move, ep) {
  const piece = b[fromRow][fromCol];
  b[move.row][move.col] = piece;
  b[fromRow][fromCol] = null;

  if (move.special === 'en-passant') {
    const capturedRow = move.row + (color(piece) === 'w' ? 1 : -1);
    b[capturedRow][move.col] = null;
  }
  if (move.special === 'castle-k') {
    const r = move.row;
    b[r][5] = b[r][7]; b[r][7] = null;
  }
  if (move.special === 'castle-q') {
    const r = move.row;
    b[r][3] = b[r][0]; b[r][0] = null;
  }
}

// ─── Full move application (updates game state) ────────────────────────────────

function applyMove(fromRow, fromCol, move, promotionPiece) {
  // Save snapshot for undo
  history.push({
    board: cloneBoard(board),
    turn,
    enPassantTarget,
    castlingRights: { ...castlingRights },
    lastMove,
    capturedByWhite: [...capturedByWhite],
    capturedByBlack: [...capturedByBlack],
  });

  const piece = board[fromRow][fromCol];
  const c = color(piece);
  const t = type(piece);
  const captured = board[move.row][move.col];

  // Track captured piece
  if (captured) {
    if (c === 'w') capturedByWhite.push(captured);
    else capturedByBlack.push(captured);
  }
  if (move.special === 'en-passant') {
    const capturedRow = move.row + (c === 'w' ? 1 : -1);
    const ep = board[capturedRow][move.col];
    if (ep) {
      if (c === 'w') capturedByWhite.push(ep);
      else capturedByBlack.push(ep);
    }
  }

  applyMoveToBoard(board, fromRow, fromCol, move, enPassantTarget);

  // Promotion
  if (move.special === 'promote' && promotionPiece) {
    board[move.row][move.col] = c + promotionPiece;
  }

  // Update en passant target
  enPassantTarget = move.special === 'double-push'
    ? { row: fromRow + (c === 'w' ? -1 : 1), col: fromCol }
    : null;

  // Update castling rights
  if (t === 'K') { castlingRights[c + 'K'] = false; castlingRights[c + 'Q'] = false; }
  if (t === 'R') {
    if (fromCol === 0) castlingRights[c + 'Q'] = false;
    if (fromCol === 7) castlingRights[c + 'K'] = false;
  }

  lastMove = { from: { row: fromRow, col: fromCol }, to: { row: move.row, col: move.col } };
  turn = opponent(c);
  selected = null;
  legalMoves = [];
}

// ─── Game status ───────────────────────────────────────────────────────────────

function getGameStatus() {
  const hasLegal = hasAnyLegalMove(board, turn);
  const inCheck = isInCheck(board, turn);

  if (!hasLegal && inCheck)  return 'checkmate';
  if (!hasLegal && !inCheck) return 'stalemate';
  if (inCheck)               return 'check';
  return 'playing';
}

function hasAnyLegalMove(b, c) {
  for (let r = 0; r < 8; r++)
    for (let cc = 0; cc < 8; cc++)
      if (color(b[r][cc]) === c && getLegalMoves(b, r, cc, enPassantTarget, castlingRights).length > 0)
        return true;
  return false;
}

// ─── Rendering ─────────────────────────────────────────────────────────────────

function renderBoard() {
  boardEl.innerHTML = '';
  const status = getGameStatus();
  const kingPos = isInCheck(board, turn) ? findKing(board, turn) : null;

  for (let r = 0; r < 8; r++) {
    for (let c = 0; c < 8; c++) {
      const sq = document.createElement('div');
      sq.className = 'square ' + ((r + c) % 2 === 0 ? 'light' : 'dark');
      sq.dataset.row = r;
      sq.dataset.col = c;

      // Highlights
      if (lastMove) {
        if ((lastMove.from.row === r && lastMove.from.col === c) ||
            (lastMove.to.row === r   && lastMove.to.col === c)) {
          sq.classList.add('last-move');
        }
      }
      if (selected && selected.row === r && selected.col === c) {
        sq.classList.add('selected');
      }
      if (kingPos && kingPos.row === r && kingPos.col === c) {
        sq.classList.add('in-check');
      }

      // Legal move dots
      const lm = legalMoves.find(m => m.row === r && m.col === c);
      if (lm) {
        sq.classList.add(board[r][c] && color(board[r][c]) !== turn ? 'legal-capture' : 'legal-move');
      }

      // Piece
      if (board[r][c]) {
        const piece = document.createElement('span');
        piece.className = 'piece';
        piece.textContent = PIECES[board[r][c]];
        sq.appendChild(piece);
      }

      sq.addEventListener('click', () => handleSquareClick(r, c));
      boardEl.appendChild(sq);
    }
  }

  // Status bar
  statusEl.className = 'status';
  if (status === 'checkmate') {
    const winner = opponent(turn) === 'w' ? 'White' : 'Black';
    statusEl.textContent = `Checkmate! ${winner} wins!`;
    statusEl.classList.add('checkmate');
    gameOver = true;
  } else if (status === 'stalemate') {
    statusEl.textContent = 'Stalemate! Draw!';
    statusEl.classList.add('stalemate');
    gameOver = true;
  } else if (status === 'check') {
    const playerName = turn === 'w' ? 'White' : 'Black';
    statusEl.textContent = `${playerName} is in Check!`;
    statusEl.classList.add('check');
  } else {
    const playerName = turn === 'w' ? 'White' : 'Black';
    statusEl.textContent = `${playerName}'s turn`;
  }

  // Captured pieces
  capturedWhiteEl.textContent = capturedByWhite.map(p => PIECES[p]).join('');
  capturedBlackEl.textContent = capturedByBlack.map(p => PIECES[p]).join('');
}

// ─── Interaction ───────────────────────────────────────────────────────────────

function handleSquareClick(row, col) {
  if (gameOver) return;

  // If a move is already selected and this is a legal target
  const existingMove = legalMoves.find(m => m.row === row && m.col === col);

  if (existingMove) {
    if (existingMove.special === 'promote') {
      showPromotionModal(row, col, () => {
        // callback with chosen piece handled inside modal
      }, selected.row, selected.col, existingMove);
    } else {
      applyMove(selected.row, selected.col, existingMove, null);
      renderBoard();
    }
    return;
  }

  // Select a new piece
  if (board[row][col] && color(board[row][col]) === turn) {
    selected = { row, col };
    legalMoves = getLegalMoves(board, row, col, enPassantTarget, castlingRights);
  } else {
    selected = null;
    legalMoves = [];
  }

  renderBoard();
}

function showPromotionModal(toRow, toCol, _cb, fromRow, fromCol, move) {
  const c = turn;
  const pieces = ['Q', 'R', 'B', 'N'];
  promotionPiecesEl.innerHTML = '';
  promotionModal.classList.remove('hidden');

  for (const p of pieces) {
    const btn = document.createElement('button');
    btn.className = 'promo-btn';
    btn.textContent = PIECES[c + p];
    btn.addEventListener('click', () => {
      promotionModal.classList.add('hidden');
      applyMove(fromRow, fromCol, move, p);
      renderBoard();
    });
    promotionPiecesEl.appendChild(btn);
  }
}

// ─── Undo ──────────────────────────────────────────────────────────────────────

function undo() {
  if (history.length === 0) return;
  const snap = history.pop();
  board = snap.board;
  turn = snap.turn;
  enPassantTarget = snap.enPassantTarget;
  castlingRights = snap.castlingRights;
  lastMove = snap.lastMove;
  capturedByWhite = snap.capturedByWhite;
  capturedByBlack = snap.capturedByBlack;
  selected = null;
  legalMoves = [];
  gameOver = false;
  renderBoard();
}

// ─── New game ──────────────────────────────────────────────────────────────────

function newGame() {
  board = INITIAL_BOARD.map(row => [...row]);
  turn = 'w';
  selected = null;
  legalMoves = [];
  history = [];
  lastMove = null;
  capturedByWhite = [];
  capturedByBlack = [];
  enPassantTarget = null;
  castlingRights = { wK: true, wQ: true, bK: true, bQ: true };
  gameOver = false;
  promotionModal.classList.add('hidden');
  renderBoard();
}

// ─── Init ──────────────────────────────────────────────────────────────────────

document.getElementById('new-game-btn').addEventListener('click', newGame);
document.getElementById('undo-btn').addEventListener('click', undo);

buildLabels();
newGame();
