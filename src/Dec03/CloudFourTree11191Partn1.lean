import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree11191
def cn100 : Cut := ⟨11191,[(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def tn100 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (0,0) (.branch (2,3) .done .done) .done)) .done)
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn101 : Cut := ⟨11191,[(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨24860813393163876,[0, 2, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10461649508594438,[0, 2, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5689542893539510,[0, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8396968566876505,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16175225627358230,[0, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6473394048395374,[0, 8, 5, 10, 1, 11, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn101 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done .done) .done)
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨11191,[(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]⟩
theorem splitn10 : WormCoverage.split cn10.box 8 (-4305441243766195) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 8 (-4305441243766195) splitn10 arean100 arean101
def cn1100 : Cut := ⟨11191,[(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-8610882487532389,-4305441243766195)]⟩
def fn1100 : AnnotatedLeaf := [⟨⟨27314664190814234,[0, 2, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11494251563298808,[0, 2, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6251121034479052,[0, 8, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9225779261434904,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17771777987900936,[0, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn1100 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (2,1) .done (.branch (1,3) .done .done)) .done) .done)
theorem checkn1100 : CornerKernel.rawCheck fn1100 tn1100 cn1100.box = true := by decide +kernel
theorem arean1100 : StrictCut cn1100 := physical cn1100 fn1100 tn1100 checkn1100
def cn1101 : Cut := ⟨11191,[(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]⟩
def fn1101 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def tn1101 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)
theorem checkn1101 : CornerKernel.rawCheck fn1101 tn1101 cn1101.box = true := by decide +kernel
theorem arean1101 : StrictCut cn1101 := physical cn1101 fn1101 tn1101 checkn1101
def cn110 : Cut := ⟨11191,[(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]⟩
theorem splitn110 : WormCoverage.split cn110.box 6 (-12916323731298583) = some (cn1100.box,cn1101.box) := by decide +kernel
theorem arean110 : StrictCut cn110 :=
  CloudFourSplit.join cn110 cn1100 cn1101 6 (-12916323731298583) splitn110 arean1100 arean1101
def cn1110 : Cut := ⟨11191,[(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn1110 : AnnotatedLeaf := [⟨⟨24860813393163876,[0, 2, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10461649508594438,[0, 2, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5689542893539510,[0, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8396968566876505,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16175225627358230,[0, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6473394048395374,[0, 8, 5, 10, 1, 11, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn1110 : CornerProof.Search := .done
theorem checkn1110 : CornerKernel.rawCheck fn1110 tn1110 cn1110.box = true := by decide +kernel
theorem arean1110 : StrictCut cn1110 := physical cn1110 fn1110 tn1110 checkn1110
def cn1111 : Cut := ⟨11191,[(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn1111 : AnnotatedLeaf := [⟨⟨27314664190814234,[0, 2, 10, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11494251563298808,[0, 2, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6251121034479052,[0, 8, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9225779261434904,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17771777987900936,[0, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn1111 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (2,1) .done (.branch (1,3) (.branch (0,0) .done (.branch (0,3) .done (.branch (2,3) (.branch (0,1) .done .done) .done))) .done)) .done) .done)
theorem checkn1111 : CornerKernel.rawCheck fn1111 tn1111 cn1111.box = true := by decide +kernel
theorem arean1111 : StrictCut cn1111 := physical cn1111 fn1111 tn1111 checkn1111
def cn111 : Cut := ⟨11191,[(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
theorem splitn111 : WormCoverage.split cn111.box 6 (-12916323731298583) = some (cn1110.box,cn1111.box) := by decide +kernel
theorem arean111 : StrictCut cn111 :=
  CloudFourSplit.join cn111 cn1110 cn1111 6 (-12916323731298583) splitn111 arean1110 arean1111
def cn11 : Cut := ⟨11191,[(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]⟩
theorem splitn11 : WormCoverage.split cn11.box 8 (-4305441243766195) = some (cn110.box,cn111.box) := by decide +kernel
theorem arean11 : StrictCut cn11 :=
  CloudFourSplit.join cn11 cn110 cn111 8 (-4305441243766195) splitn11 arean110 arean111
def cn1 : Cut := ⟨11191,[(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-12916323731298583,-10763603109415486),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 5 (-5439393586742557) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 5 (-5439393586742557) splitn1 arean10 arean11
end FifthStrict.CloudFourTree11191
