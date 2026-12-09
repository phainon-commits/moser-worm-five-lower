import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0523
def c11807 : Cut := ⟨11807,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f11807 : AnnotatedLeaf := [⟨⟨4413558619588522,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨39974886464802263,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15643662736920741,[7, 0, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨12025486216616408,[7, 0, 2, 5, 10, 1, 6, 4]⟩,.terminal⟩]
def t11807 : CornerProof.Search := (.branch (2,0) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)
def c11808 : Cut := ⟨11808,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f11808 : AnnotatedLeaf := [⟨⟨4413558619588522,[0, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨39974886464802263,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨15643662736920741,[7, 0, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨12025486216616408,[7, 0, 2, 5, 10, 1, 6, 4]⟩,.terminal⟩]
def t11808 : CornerProof.Search := (.branch (2,0) (.branch (0,3) (.branch (1,3) .done .done) .done) .done)
def c11825 : Cut := ⟨11825,[(61310060517579817,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f11825 : AnnotatedLeaf := [⟨⟨4491511965970633,[8, 1, 4, 12, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨6338171992402897,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5550469287088111,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨55677440792466292,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t11825 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done .done)))
def c11826 : Cut := ⟨11826,[(61310060517579817,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f11826 : AnnotatedLeaf := [⟨⟨4491511965970633,[8, 1, 4, 12, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨6338171992402897,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5550469287088111,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨55677440792466292,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t11826 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done .done)))
def c11828 : Cut := ⟨11828,[(61310060517579817,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f11828 : AnnotatedLeaf := [⟨⟨7336542719329076,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10170478832488487,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5560964769451077,[0, 9, 7, 8, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨48989607716659294,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t11828 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done .done)))
def c11829 : Cut := ⟨11829,[(61310060517579817,62489100142917890),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f11829 : AnnotatedLeaf := [⟨⟨4491511965970633,[8, 1, 4, 12, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨6338171992402897,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5550469287088111,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨55677440792466292,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t11829 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done .done)))
def c11838 : Cut := ⟨11838,[(61310060517579817,62489100142917890),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f11838 : AnnotatedLeaf := [⟨⟨7336542719329076,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10170478832488487,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5560964769451077,[0, 9, 7, 8, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨48989607716659294,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t11838 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done .done)))
def c11840 : Cut := ⟨11840,[(61310060517579817,62489100142917890),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f11840 : AnnotatedLeaf := [⟨⟨4491511965970633,[8, 1, 4, 12, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨6338171992402897,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5550469287088111,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨55677440792466292,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t11840 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done .done)))
def cuts : List Cut := [c11807,c11808,c11825,c11826,c11828,c11829,c11838,c11840]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11807,t11807,c11807.box),(f11808,t11808,c11808.box),(f11825,t11825,c11825.box),(f11826,t11826,c11826.box),(f11828,t11828,c11828.box),(f11829,t11829,c11829.box),(f11838,t11838,c11838.box),(f11840,t11840,c11840.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11807 : FifthStrict.CornerKernel.rawCheck f11807 t11807 c11807.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11807 : StrictCut c11807 := physical c11807 f11807 t11807 check11807
theorem check11808 : FifthStrict.CornerKernel.rawCheck f11808 t11808 c11808.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11808 : StrictCut c11808 := physical c11808 f11808 t11808 check11808
theorem check11825 : FifthStrict.CornerKernel.rawCheck f11825 t11825 c11825.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11825 : StrictCut c11825 := physical c11825 f11825 t11825 check11825
theorem check11826 : FifthStrict.CornerKernel.rawCheck f11826 t11826 c11826.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11826 : StrictCut c11826 := physical c11826 f11826 t11826 check11826
theorem check11828 : FifthStrict.CornerKernel.rawCheck f11828 t11828 c11828.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11828 : StrictCut c11828 := physical c11828 f11828 t11828 check11828
theorem check11829 : FifthStrict.CornerKernel.rawCheck f11829 t11829 c11829.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11829 : StrictCut c11829 := physical c11829 f11829 t11829 check11829
theorem check11838 : FifthStrict.CornerKernel.rawCheck f11838 t11838 c11838.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11838 : StrictCut c11838 := physical c11838 f11838 t11838 check11838
theorem check11840 : FifthStrict.CornerKernel.rawCheck f11840 t11840 c11840.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11840 : StrictCut c11840 := physical c11840 f11840 t11840 check11840
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11807
  · exact area11808
  · exact area11825
  · exact area11826
  · exact area11828
  · exact area11829
  · exact area11838
  · exact area11840
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0523
