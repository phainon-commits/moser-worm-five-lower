import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree18421
def cn00 : Cut := ⟨18421,[(56593902016227524,58951981266903670),(318340698841279812,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨16270279165282294,[0, 2, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4797707444872773,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨37749845219354760,[2, 10, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5557152935518190,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7682609272899916,[0, 2, 1, 11, 4]⟩,.terminal⟩]
def tn00 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done))
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨18421,[(56593902016227524,58951981266903670),(318340698841279812,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨13826206946602315,[0, 2, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4077010316062064,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨32079177431615338,[2, 10, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4722374197754581,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6528550900568227,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨10824274245325408,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨18421,[(56593902016227524,58951981266903670),(318340698841279812,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 5 (-5439393586742557) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 5 (-5439393586742557) splitn0 arean00 arean01
def cn100 : Cut := ⟨18421,[(56593902016227524,58951981266903670),(318340698841279812,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨13826206946602315,[0, 2, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4077010316062064,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨32079177431615338,[2, 10, 1, 4, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨4722374197754581,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6528550900568227,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨10824274245325408,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn100 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done .done) .done)
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn101 : Cut := ⟨18421,[(56593902016227524,58951981266903670),(318340698841279812,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨13826206946602315,[0, 2, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4077010316062064,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨32079177431615338,[2, 10, 1, 4, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨4722374197754581,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6528550900568227,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨10824274245325408,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def tn101 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (2,3) .done (.branch (1,3) .done .done))) .done)
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨18421,[(56593902016227524,58951981266903670),(318340698841279812,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]⟩
theorem splitn10 : WormCoverage.split cn10.box 8 (-4305441243766195) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 8 (-4305441243766195) splitn10 arean100 arean101
def cn11 : Cut := ⟨18421,[(56593902016227524,58951981266903670),(318340698841279812,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨13826206946602315,[0, 2, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4077010316062064,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨32079177431615338,[2, 10, 1, 4, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4722374197754581,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6528550900568227,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨10824274245325408,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := (.branch (2,0) (.branch (0,0) (.branch (1,3) .done .done) (.branch (2,3) .done (.branch (2,1) .done (.branch (0,3) .done (.branch (1,3) (.branch (0,1) .done .done) .done))))) .done)
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨18421,[(56593902016227524,58951981266903670),(318340698841279812,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 5 (-5439393586742557) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 5 (-5439393586742557) splitn1 arean10 arean11
def cn : Cut := ⟨18421,[(56593902016227524,58951981266903670),(318340698841279812,339563412097365133),(0,14148475504056880),(-10878787173485114,0),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]⟩
theorem splitn : WormCoverage.split cn.box 3 (-5439393586742557) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (-5439393586742557) splitn arean0 arean1
end FifthStrict.CloudFourTree18421
