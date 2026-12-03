import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree08368
def cn000 : Cut := ⟨8368,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def fn000 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 4 9 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def tn000 : CornerProof.Search := .done
theorem checkn000 : CornerKernel.rawCheck fn000 tn000 cn000.box = true := by decide +kernel
theorem arean000 : StrictCut cn000 := physical cn000 fn000 tn000 checkn000
def cn0010 : Cut := ⟨8368,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]⟩
def fn0010 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def tn0010 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) (.branch (0,0) .done (.branch (1,1) (.branch (2,3) (.branch (2,1) .done .done) .done) .done)) .done))
theorem checkn0010 : CornerKernel.rawCheck fn0010 tn0010 cn0010.box = true := by decide +kernel
theorem arean0010 : StrictCut cn0010 := physical cn0010 fn0010 tn0010 checkn0010
def cn0011 : Cut := ⟨8368,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]⟩
def fn0011 : AnnotatedLeaf := [⟨⟨4907037553460454,[0, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3595324315451007,[0, 9, 2, 7, 1, 3, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25616241980895990,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31503206967656958,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6435783220463524,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def tn0011 : CornerProof.Search := .done
theorem checkn0011 : CornerKernel.rawCheck fn0011 tn0011 cn0011.box = true := by decide +kernel
theorem arean0011 : StrictCut cn0011 := physical cn0011 fn0011 tn0011 checkn0011
def cn001 : Cut := ⟨8368,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]⟩
theorem splitn001 : WormCoverage.split cn001.box 4 (-6458161865649292) = some (cn0010.box,cn0011.box) := by decide +kernel
theorem arean001 : StrictCut cn001 :=
  CloudFourSplit.join cn001 cn0010 cn0011 4 (-6458161865649292) splitn001 arean0010 arean0011
def cn00 : Cut := ⟨8368,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]⟩
theorem splitn00 : WormCoverage.split cn00.box 8 (-2152720621883098) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 8 (-2152720621883098) splitn00 arean000 arean001
def cn01 : Cut := ⟨8368,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,0) (.branch (1,1) .done .done) .done)) .done))
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨8368,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 7 (2719696793371278) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 7 (2719696793371278) splitn0 arean00 arean01
def cn1 : Cut := ⟨8368,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨4907037553460454,[0, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3595324315451007,[0, 9, 2, 7, 1, 3, 5]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25616241980895990,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31503206967656958,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6435783220463524,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨8368,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 5 (8159090380113834) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (8159090380113834) splitn arean0 arean1
end FifthStrict.CloudFourTree08368
