import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35532
def cn0 : Cut := ⟨35532,[(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,14148475504056880),(0,5439393586742556),(-8587731103143943,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨45255188917527279,[0, 9, 8, 10, 1, 3, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨26802405120400656,[0, 9, 2, 10, 1, 6]⟩,(.rotate 5 .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1000 : Cut := ⟨35532,[(56593902016227524,66026219018932111),(205152894808824767,212227132560853208),(0,7074237752028440),(0,5439393586742556),(-8587731103143943,-4293865551571972),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn1000 : AnnotatedLeaf := [⟨⟨3017275564502776,[0, 9, 7, 2, 8, 10, 1, 3, 6, 4]⟩,(.cut 3 8 true (.side 8 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13846338541359951,[0, 9, 2, 8, 10, 1, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨31121359716186113,[0, 2, 8, 1, 3, 6, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5264066945303615,[0, 2, 8, 10, 1, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨10173011440748671,[0, 7, 2, 8, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8635541829826807,[0, 9, 7, 2, 8, 1, 6, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def tn1000 : CornerProof.Search := (.branch (0,0) .done .done)
theorem checkn1000 : CornerKernel.rawCheck fn1000 tn1000 cn1000.box = true := by decide +kernel
theorem arean1000 : StrictCut cn1000 := physical cn1000 fn1000 tn1000 checkn1000
def cn1001 : Cut := ⟨35532,[(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(0,7074237752028440),(0,5439393586742556),(-8587731103143943,-4293865551571972),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn1001 : AnnotatedLeaf := [⟨⟨8088148750122921,[0, 7, 2, 10, 1, 3, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12991431896571538,[0, 2, 1, 6, 12]⟩,.terminal⟩,⟨⟨4047614997005648,[0, 9, 2, 10, 1, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨6851129474795735,[0, 7, 8, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10892330409176872,[0, 2, 1, 3, 6, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨29186938510255220,[0, 7, 8, 1, 6, 4]⟩,(.rotate 3 .terminal)⟩]
def tn1001 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done (.branch (0,3) (.branch (0,1) .done .done) .done)))
theorem checkn1001 : CornerKernel.rawCheck fn1001 tn1001 cn1001.box = true := by decide +kernel
theorem arean1001 : StrictCut cn1001 := physical cn1001 fn1001 tn1001 checkn1001
def cn100 : Cut := ⟨35532,[(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,7074237752028440),(0,5439393586742556),(-8587731103143943,-4293865551571972),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn100 : WormCoverage.split cn100.box 0 (66026219018932111) = some (cn1000.box,cn1001.box) := by decide +kernel
theorem arean100 : StrictCut cn100 :=
  CloudFourSplit.join cn100 cn1000 cn1001 0 (66026219018932111) splitn100 arean1000 arean1001
def cn1010 : Cut := ⟨35532,[(56593902016227524,66026219018932111),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(0,5439393586742556),(-8587731103143943,-4293865551571972),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn1010 : AnnotatedLeaf := [⟨⟨191614040856183,[0, 2, 8, 10, 1, 3, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨342016830472600,[0, 9, 7, 2, 8, 1, 3, 6, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨29989169222320212,[0, 7, 2, 8, 1, 3, 6]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21764651555626255,[0, 2, 8, 1, 6]⟩,.terminal⟩,⟨⟨19770142388652684,[0, 7, 2, 8, 1, 6, 4]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def tn1010 : CornerProof.Search := .done
theorem checkn1010 : CornerKernel.rawCheck fn1010 tn1010 cn1010.box = true := by decide +kernel
theorem arean1010 : StrictCut cn1010 := physical cn1010 fn1010 tn1010 checkn1010
def cn1011 : Cut := ⟨35532,[(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(0,5439393586742556),(-8587731103143943,-4293865551571972),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn1011 : AnnotatedLeaf := [⟨⟨12980123151791670,[0, 7, 2, 1, 3, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23088476572552804,[0, 7, 8, 1, 3, 6, 4]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨35988994313583461,[0, 2, 1, 6, 4]⟩,.terminal⟩]
def tn1011 : CornerProof.Search := (.branch (0,3) .done .done)
theorem checkn1011 : CornerKernel.rawCheck fn1011 tn1011 cn1011.box = true := by decide +kernel
theorem arean1011 : StrictCut cn1011 := physical cn1011 fn1011 tn1011 checkn1011
def cn101 : Cut := ⟨35532,[(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(0,5439393586742556),(-8587731103143943,-4293865551571972),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn101 : WormCoverage.split cn101.box 0 (66026219018932111) = some (cn1010.box,cn1011.box) := by decide +kernel
theorem arean101 : StrictCut cn101 :=
  CloudFourSplit.join cn101 cn1010 cn1011 0 (66026219018932111) splitn101 arean1010 arean1011
def cn10 : Cut := ⟨35532,[(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,14148475504056880),(0,5439393586742556),(-8587731103143943,-4293865551571972),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn10 : WormCoverage.split cn10.box 2 (7074237752028440) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 2 (7074237752028440) splitn10 arean100 arean101
def cn11 : Cut := ⟨35532,[(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,14148475504056880),(0,5439393586742556),(-4293865551571972,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 7, 8, 1, 3, 6, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨35532,[(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,14148475504056880),(0,5439393586742556),(-8587731103143943,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 4 (-4293865551571972) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 4 (-4293865551571972) splitn1 arean10 arean11
def cn : Cut := ⟨35532,[(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(0,14148475504056880),(0,5439393586742556),(-8587731103143943,0),(-679924198342820,0),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,0)]⟩
theorem splitn : WormCoverage.split cn.box 8 (-4305441243766195) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (-4305441243766195) splitn arean0 arean1
end FifthStrict.CloudFourTree35532
