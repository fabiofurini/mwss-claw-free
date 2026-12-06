// The running example of Supplementary Information, Section S1 (Figure S2): a claw-free graph with 11 vertices and
// 19 edges. Positions are the TikZ coordinates of the paper (\graphG), weight offsets those of \weightsG.
// Default weights: those of the paper.
window.MWSS = window.MWSS || {};
window.MWSS.EX1 = {
  vertices: [
    {id: 's',   label: 's',   x: -3.2, y: 0,    w: true},
    {id: 't',   label: 't',   x: 3.2,  y: 0,    w: true},
    {id: 'a1',  label: 'a_1', x: 0,    y: 1.7,  w: true},
    {id: 'a2',  label: 'a_2', x: 0,    y: -1.7, w: true},
    {id: 'b1',  label: 'b_1', x: -2.8, y: 3.5,  w: true},
    {id: 'b2',  label: 'b_2', x: -2.0, y: 1.7,  w: true},
    {id: 'b3',  label: 'b_3', x: -2.8, y: -3.3, w: true},
    {id: 'c1',  label: 'c_1', x: 2.8,  y: 3.5,  w: true},
    {id: 'c2',  label: 'c_2', x: 2.8,  y: -3.3, w: true},
    {id: 'u',   label: 'u',   x: -1.4, y: -4.9, w: true},
    {id: "u'",  label: "u'",  x: 1.4,  y: -4.9, w: true}
  ],
  edges: "s-a1 s-a2 s-b1 s-b2 s-b3 t-a1 t-a2 t-c1 t-c2 a1-b1 a1-b2 a1-c1 a2-b3 a2-c2 b1-b2 b1-c1 b3-u u-u' u'-c2"
    .split(' ').map(e => e.split('-')),
  weights: {s: 11, t: 10, a1: 4, a2: 12, b1: 8, b2: 7, b3: 3, c1: 6, c2: 5, u: 2, "u'": 1},
  extent: [[-4.3, 4.35], [4.3, -5.65]],
  // Values printed in the Supplementary Information, Sections S1.1-S1.2 and Table S1 (precomputed display only).
  si: {
    h: 'a2', hp: 'b1', caseI: 20, caseII: 21, pair: ['s', 't'], pairWeight: 21,
    W: ['a1', 'a2'], Fs: ['b1', 'b2', 'b3'], Ft: ['c1', 'c2'], SF: ['u', "u'"], u: 'u',
    Z1: ['b1', 'b2'], Z2: ['b3'],
    C1: [['s', 't', 'u'], 23], C2: [['s', 'c1', 'c2'], 22], C3: [['t', 'b1', 'b3'], 21], C4: [['a2', 'b2', 'c1'], 25],
    triple: ['a2', 'b2', 'c1'], tripleWeight: 25
  }
};
