import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21943
def cn00 : Cut := ⟨21943,[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨1866542301894397,[0, 8, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18846774617257276,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13311734230146971,[0, 9, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) .terminal)⟩,⟨⟨8391418690983704,[0, 9, 8, 5, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨344660263309881,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨29296463934335705,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def tn00 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (0,1) .done (.branch (2,3) .done .done))))
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨21943,[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 7]⟩,.terminal⟩]
def tn01 : CornerProof.Search := .done
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨21943,[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 7 (2719696793371278) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 7 (2719696793371278) splitn0 arean00 arean01
def cn10 : Cut := ⟨21943,[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨1866542301894397,[0, 8, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18846774617257276,[0, 8, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨13311734230146971,[0, 9, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) .terminal)⟩,⟨⟨8391418690983704,[0, 9, 8, 5, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨344660263309881,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨29296463934335705,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (1,0) .done .done)
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨21943,[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 5, 10, 11, 7]⟩,.terminal⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨21943,[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 7 (2719696793371278) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 7 (2719696793371278) splitn1 arean10 arean11
def cn : Cut := ⟨21943,[(56593902016227524,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 3 (8159090380113834) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 3 (8159090380113834) splitn arean0 arean1
end FifthStrict.CloudFourTree21943
