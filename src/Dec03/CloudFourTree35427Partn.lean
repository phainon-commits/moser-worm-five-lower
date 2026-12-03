import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35427
def cn00 : Cut := ⟨35427,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨1499813681334273,[9, 2, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨10586343600396347,[0, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨46459832689018443,[9, 2, 7, 1, 4, 12]⟩,.terminal⟩,⟨⟨13511604067178871,[2, 1, 3, 5, 12, 0]⟩,.terminal⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨35427,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨439460747235654,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1237273565339526,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28835780568331217,[2, 10, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26585884372165263,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14959194784856273,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨35427,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 7 (-2719696793371279) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 7 (-2719696793371279) splitn0 arean00 arean01
def cn1 : Cut := ⟨35427,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨16880384629320313,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18031642179965636,[2, 7, 1, 8, 4, 0, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨37145567228641986,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨35427,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree35427
