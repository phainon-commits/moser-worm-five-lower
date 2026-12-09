import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0201
def c676 : Cut := ⟨676,[(9432317002704587,10611356628042660),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(3229080932824645,4305441243766194),(0,2719696793371278),(4305441243766194,6458161865649291),(-1359848396685640,0),(0,2152720621883097)]⟩
def f676 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def t676 : CornerProof.Search := (.branch (2,3) (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (2,0) (.branch (0,3) .done .done) .done))) .done) .done)
def c698 : Cut := ⟨698,[(56593902016227524,61310060517579817),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,13938446066027800),(-5381801554707744,-5112711476972357),(4079545190056917,5439393586742556),(-8482562324069647,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f698 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 7, 2, 8, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t698 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (2,3) .done (.branch (1,3) (.branch (2,0) .done (.branch (0,3) .done .done)) .done)) .done))
def c729 : Cut := ⟨729,[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,8842797190035550),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1614540466412324)]⟩
def f729 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩]
def t729 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (1,0) (.branch (0,1) (.branch (2,3) .done .done) .done) .done)) .done))
def c781 : Cut := ⟨781,[(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,8842797190035550),(8159090380113834,9518938776799473),(7534522176590839,8610882487532388),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194)]⟩
def f781 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4]⟩,.terminal⟩]
def t781 : CornerProof.Search := (.branch (1,1) (.branch (1,0) (.branch (0,1) .done (.branch (0,3) (.branch (2,1) (.branch (0,0) .done .done) .done) .done)) .done) .done)
def c825 : Cut := ⟨825,[(0,4716158501352293),(113187804032455044,120262041784483484),(212227132560853208,219301370312881648),(-21757574346970227,-19037877553598949),(8610882487532388,11464794836422622),(-21757574346970227,-16318180760227671),(12916323731298582,15995844804241867),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]⟩
def f825 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 1, 6, 4, 7, 11]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t825 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,0) (.branch (0,3) (.branch (2,0) .done (.branch (0,0) .done .done)) .done) .done)) .done)
def c832 : Cut := ⟨832,[(0,4716158501352293),(113187804032455044,120262041784483484),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,9687242798473936),(-8159090380113836,-5439393586742557),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]⟩
def f832 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 4]⟩,(.rotate 4 .terminal)⟩]
def t832 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done (.branch (2,3) .done (.branch (0,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done))))
def c875 : Cut := ⟨875,[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-1359848396685640,0),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-1345450388676937,-1076360310941549)]⟩
def f875 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t875 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (2,3) .done (.branch (0,0) (.branch (0,3) .done (.branch (2,1) .done .done)) .done))))
def c897 : Cut := ⟨897,[(60720540704910780,61015300611245298),(332489174345336692,334257733783343802),(4421398595017775,4863538454519552),(-4079545190056918,-3399620991714099),(-2152720621883098,-1614540466412324),(-8159090380113836,-7479166181771017),(-3229080932824647,-2690900777353873),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f897 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t897 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (0,0) (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done .done) .done)) .done) .done))
def cuts : List Cut := [c676,c698,c729,c781,c825,c832,c875,c897]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f676,t676,c676.box),(f698,t698,c698.box),(f729,t729,c729.box),(f781,t781,c781.box),(f825,t825,c825.box),(f832,t832,c832.box),(f875,t875,c875.box),(f897,t897,c897.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check676 : FifthStrict.CornerKernel.rawCheck f676 t676 c676.box = true := check_of_batch batchCheckOK 0 rfl
theorem area676 : StrictCut c676 := physical c676 f676 t676 check676
theorem check698 : FifthStrict.CornerKernel.rawCheck f698 t698 c698.box = true := check_of_batch batchCheckOK 1 rfl
theorem area698 : StrictCut c698 := physical c698 f698 t698 check698
theorem check729 : FifthStrict.CornerKernel.rawCheck f729 t729 c729.box = true := check_of_batch batchCheckOK 2 rfl
theorem area729 : StrictCut c729 := physical c729 f729 t729 check729
theorem check781 : FifthStrict.CornerKernel.rawCheck f781 t781 c781.box = true := check_of_batch batchCheckOK 3 rfl
theorem area781 : StrictCut c781 := physical c781 f781 t781 check781
theorem check825 : FifthStrict.CornerKernel.rawCheck f825 t825 c825.box = true := check_of_batch batchCheckOK 4 rfl
theorem area825 : StrictCut c825 := physical c825 f825 t825 check825
theorem check832 : FifthStrict.CornerKernel.rawCheck f832 t832 c832.box = true := check_of_batch batchCheckOK 5 rfl
theorem area832 : StrictCut c832 := physical c832 f832 t832 check832
theorem check875 : FifthStrict.CornerKernel.rawCheck f875 t875 c875.box = true := check_of_batch batchCheckOK 6 rfl
theorem area875 : StrictCut c875 := physical c875 f875 t875 check875
theorem check897 : FifthStrict.CornerKernel.rawCheck f897 t897 c897.box = true := check_of_batch batchCheckOK 7 rfl
theorem area897 : StrictCut c897 := physical c897 f897 t897 check897
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area676
  · exact area698
  · exact area729
  · exact area781
  · exact area825
  · exact area832
  · exact area875
  · exact area897
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0201
