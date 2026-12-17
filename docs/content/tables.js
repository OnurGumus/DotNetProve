// Give wide tables a label for each value when the columns stack on a phone.
// Leave complex headers and merged cells in the scrollable table layout.
for (const table of document.querySelectorAll('main.prose table')) {
  if (table.tHead?.rows.length !== 1 || table.querySelector('[colspan], [rowspan]')) continue;
  const headers = Array.from(table.tHead.rows[0].cells, cell => cell.textContent.trim());
  if (headers.length < 3 || headers.some(label => !label)) continue;
  const rows = Array.from(table.tBodies).flatMap(body => Array.from(body.rows));
  if (rows.some(row => row.cells.length !== headers.length)) continue;
  for (const row of rows) {
    for (const cell of row.cells) cell.dataset.column = headers[cell.cellIndex];
  }
  table.classList.add('stack-columns');
}
