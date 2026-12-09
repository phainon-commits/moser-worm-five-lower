import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0079
def c777 : Cut := ⟨777,[(0,4716158501352293),(113187804032455044,120262041784483484),(14148475504056880,17685594380071100),(20397725950284586,21757574346970226),(8610882487532388,10763603109415485),(19037877553598947,21757574346970226),(9758912002080000,12916323731298582),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388)]⟩
def f777 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 5, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t777 : CornerProof.Search := (.branch (2,1) (.branch (0,3) (.branch (2,3) .done .done) .done) .done)
def c795 : Cut := ⟨795,[(4716158501352293,7074237752028440),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(8610882487532388,9149062643003162),(5439393586742556,8159090380113834),(8341792409797000,8610882487532388),(0,2719696793371278),(0,2152720621883097)]⟩
def f795 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t795 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (2,3) .done .done) .done))
def c814 : Cut := ⟨814,[(14148475504056880,15327515129394953),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]⟩
def f814 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t814 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def c816 : Cut := ⟨816,[(14148475504056880,18864634005409174),(141484755040568805,148558992792597245),(0,7074237752028440),(5439393586742556,6799241983428195),(2690900777353871,3229080932824645),(0,2719696793371278),(1009769726563278,4305441243766194),(0,2719696793371278),(0,4305441243766194)]⟩
def f816 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t816 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (2,3) .done .done) .done))
def c824 : Cut := ⟨824,[(0,1179039625338073),(113187804032455044,120262041784483484),(221069929750888758,222838489188895868),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]⟩
def f824 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 5, 1, 9, 4, 7, 11]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t824 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (0,1) .done .done) .done))
def c841 : Cut := ⟨841,[(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(3531644285006441,8610882487532388),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f841 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 12, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t841 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (2,1) .done .done)))
def c852 : Cut := ⟨852,[(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-3988900880068862,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f852 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t852 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) .done (.branch (2,3) .done .done)))
def c856 : Cut := ⟨856,[(58362461454234633,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4134744009249747,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f856 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t856 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done))
def cuts : List Cut := [c777,c795,c814,c816,c824,c841,c852,c856]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f777,t777,c777.box),(f795,t795,c795.box),(f814,t814,c814.box),(f816,t816,c816.box),(f824,t824,c824.box),(f841,t841,c841.box),(f852,t852,c852.box),(f856,t856,c856.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check777 : FifthStrict.CornerKernel.rawCheck f777 t777 c777.box = true := check_of_batch batchCheckOK 0 rfl
theorem area777 : StrictCut c777 := physical c777 f777 t777 check777
theorem check795 : FifthStrict.CornerKernel.rawCheck f795 t795 c795.box = true := check_of_batch batchCheckOK 1 rfl
theorem area795 : StrictCut c795 := physical c795 f795 t795 check795
theorem check814 : FifthStrict.CornerKernel.rawCheck f814 t814 c814.box = true := check_of_batch batchCheckOK 2 rfl
theorem area814 : StrictCut c814 := physical c814 f814 t814 check814
theorem check816 : FifthStrict.CornerKernel.rawCheck f816 t816 c816.box = true := check_of_batch batchCheckOK 3 rfl
theorem area816 : StrictCut c816 := physical c816 f816 t816 check816
theorem check824 : FifthStrict.CornerKernel.rawCheck f824 t824 c824.box = true := check_of_batch batchCheckOK 4 rfl
theorem area824 : StrictCut c824 := physical c824 f824 t824 check824
theorem check841 : FifthStrict.CornerKernel.rawCheck f841 t841 c841.box = true := check_of_batch batchCheckOK 5 rfl
theorem area841 : StrictCut c841 := physical c841 f841 t841 check841
theorem check852 : FifthStrict.CornerKernel.rawCheck f852 t852 c852.box = true := check_of_batch batchCheckOK 6 rfl
theorem area852 : StrictCut c852 := physical c852 f852 t852 check852
theorem check856 : FifthStrict.CornerKernel.rawCheck f856 t856 c856.box = true := check_of_batch batchCheckOK 7 rfl
theorem area856 : StrictCut c856 := physical c856 f856 t856 check856
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area777
  · exact area795
  · exact area814
  · exact area816
  · exact area824
  · exact area841
  · exact area852
  · exact area856
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0079
