import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree13094
def cn00 : Cut := ⟨13094,[(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-16214332796852089,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨6995270373586263,[5, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10253744172221258,[2, 1, 11, 7, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3349844124820409,[5, 6, 10, 1, 4, 8]⟩,(.cut 3 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11582481665323487,[5, 10, 1, 11, 7, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12857119830085614,[0, 5, 6, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13425346560550097,[5, 6, 10, 1, 7, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2128773719527698,[2, 10, 1, 11, 7, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11465013591813107,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done) .done)
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn010 : Cut := ⟨13094,[(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-16214332796852089,-12412607642192239),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn010 : AnnotatedLeaf := [⟨⟨6995270373586263,[5, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10253744172221258,[2, 1, 11, 7, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3349844124820409,[5, 6, 10, 1, 4, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11582481665323487,[5, 10, 1, 11, 7, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12857119830085614,[0, 5, 6, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13425346560550097,[5, 6, 10, 1, 7, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2128773719527698,[2, 10, 1, 11, 7, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11465013591813107,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn010 : CornerProof.Search := (.branch (2,0) (.branch (1,3) (.branch (2,3) .done (.branch (1,1) .done .done)) .done) .done)
theorem checkn010 : CornerKernel.rawCheck fn010 tn010 cn010.box = true := by decide +kernel
theorem arean010 : StrictCut cn010 := physical cn010 fn010 tn010 checkn010
def cn011 : Cut := ⟨13094,[(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-12412607642192239,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn011 : AnnotatedLeaf := [⟨⟨7336324554404631,[5, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10753665137704282,[2, 1, 11, 7, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12147185184307771,[5, 10, 1, 11, 7, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13483968291567655,[0, 5, 6, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14079898897897955,[5, 6, 10, 1, 7, 4, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨2232562013373012,[2, 10, 1, 11, 7, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12023989958672626,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn011 : CornerProof.Search := (.branch (1,3) .done .done)
theorem checkn011 : CornerKernel.rawCheck fn011 tn011 cn011.box = true := by decide +kernel
theorem arean011 : StrictCut cn011 := physical cn011 fn011 tn011 checkn011
def cn01 : Cut := ⟨13094,[(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-16214332796852089,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
theorem splitn01 : WormCoverage.split cn01.box 6 (-12412607642192239) = some (cn010.box,cn011.box) := by decide +kernel
theorem arean01 : StrictCut cn01 :=
  CloudFourSplit.join cn01 cn010 cn011 6 (-12412607642192239) splitn01 arean010 arean011
def cn0 : Cut := ⟨13094,[(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-10878787173485114),(-16214332796852089,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 5 (-16318180760227671) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 5 (-16318180760227671) splitn0 arean00 arean01
def cn1 : Cut := ⟨13094,[(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-21757574346970227,-10878787173485114),(-16214332796852089,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨6995270373586263,[5, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10253744172221258,[2, 1, 11, 7, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3349844124820409,[5, 6, 10, 1, 4, 8]⟩,(.cut 3 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11582481665323487,[5, 10, 1, 11, 7, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12857119830085614,[0, 5, 6, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13425346560550097,[5, 6, 10, 1, 7, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2128773719527698,[2, 10, 1, 11, 7, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11465013591813107,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (2,0) (.branch (1,0) (.branch (0,0) (.branch (1,1) .done .done) (.branch (1,3) .done .done)) (.branch (1,3) (.branch (0,0) .done .done) .done)) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨13094,[(56593902016227524,58951981266903670),(28296951008113761,42445426512170641),(0,7074237752028440),(-21757574346970227,-10878787173485114),(-10763603109415486,-8610882487532389),(-21757574346970227,-10878787173485114),(-16214332796852089,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 3 (-16318180760227671) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (-16318180760227671) splitn arean0 arean1
end FifthStrict.CloudFourTree13094
