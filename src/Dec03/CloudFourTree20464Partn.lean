import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree20464
def cn00 : Cut := ⟨20464,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨9524433142028982,[0, 6, 2, 7, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7578240585406512,[0, 6, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨48815351204595255,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨6139569105897186,[0, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,1) (.branch (0,3) .done (.branch (1,3) .done .done)) .done)) .done)
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨20464,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨6849803759179300,[0, 6, 2, 7, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5450136514772619,[0, 6, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8162666318438227,[0, 9, 2, 7, 1, 4, 5]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨35107136687366425,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨7706592548325866,[0, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4415469447282689,[0, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4365788762562807,[0, 2, 7, 1, 8, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) .done (.branch (1,1) .done (.branch (0,0) .done .done))))
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨20464,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 5 (-2719696793371279) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 5 (-2719696793371279) splitn0 arean00 arean01
def cn1 : Cut := ⟨20464,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨20464,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree20464
