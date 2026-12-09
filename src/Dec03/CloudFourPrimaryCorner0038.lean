import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0038
def c681 : Cut := ⟨681,[(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(12916323731298582,14006533511814221),(577076124156507,5439393586742556),(8610882487532388,12700900348162794),(-2719696793371279,-1359848396685640),(0,4305441243766194)]⟩
def f681 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t681 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c694 : Cut := ⟨694,[(56593902016227524,61310060517579817),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-7360541998090025,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-2421810699618486,-2152720621883098)]⟩
def f694 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t694 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done .done))
def c699 : Cut := ⟨699,[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(2652839157010665,3537118876014220),(13598483966856391,16318180760227669),(-7360046962418984,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4990872533805354),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f699 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 3, 6, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩]
def t699 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
def c711 : Cut := ⟨711,[(60131020892241743,61310060517579817),(205152894808824767,206921454246831877),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-5919981710178518,-5785436671310825),(6799241983428195,8159090380113834),(-8093640827737156,-7534522176590841),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f711 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t711 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c712 : Cut := ⟨712,[(60131020892241743,61310060517579817),(208690013684838987,209132153544340764),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6592706904516986,-6458161865649292),(5439393586742556,6351103015883381),(-7803612254326228,-7669067215458535),(1359848396685639,2719696793371278),(-2152720621883098,-1468451620835768)]⟩
def f712 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t712 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c751 : Cut := ⟨751,[(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-7673568112926128,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f751 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 3, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t751 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c756 : Cut := ⟨756,[(70742377520284405,75458536021636699),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9880084772790121,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-11847510732756566),(5439393586742556,5779355685913965),(-4305441243766195,-2152720621883098)]⟩
def f756 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 8, 10, 11, 1, 3, 6, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t756 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c785 : Cut := ⟨785,[(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,11203745305317957),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(8159090380113834,10878787173485113),(2152720621883097,4305441243766194)]⟩
def f785 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 1, 10, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t785 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done .done) .done)
def cuts : List Cut := [c681,c694,c699,c711,c712,c751,c756,c785]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f681,t681,c681.box),(f694,t694,c694.box),(f699,t699,c699.box),(f711,t711,c711.box),(f712,t712,c712.box),(f751,t751,c751.box),(f756,t756,c756.box),(f785,t785,c785.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check681 : FifthStrict.CornerKernel.rawCheck f681 t681 c681.box = true := check_of_batch batchCheckOK 0 rfl
theorem area681 : StrictCut c681 := physical c681 f681 t681 check681
theorem check694 : FifthStrict.CornerKernel.rawCheck f694 t694 c694.box = true := check_of_batch batchCheckOK 1 rfl
theorem area694 : StrictCut c694 := physical c694 f694 t694 check694
theorem check699 : FifthStrict.CornerKernel.rawCheck f699 t699 c699.box = true := check_of_batch batchCheckOK 2 rfl
theorem area699 : StrictCut c699 := physical c699 f699 t699 check699
theorem check711 : FifthStrict.CornerKernel.rawCheck f711 t711 c711.box = true := check_of_batch batchCheckOK 3 rfl
theorem area711 : StrictCut c711 := physical c711 f711 t711 check711
theorem check712 : FifthStrict.CornerKernel.rawCheck f712 t712 c712.box = true := check_of_batch batchCheckOK 4 rfl
theorem area712 : StrictCut c712 := physical c712 f712 t712 check712
theorem check751 : FifthStrict.CornerKernel.rawCheck f751 t751 c751.box = true := check_of_batch batchCheckOK 5 rfl
theorem area751 : StrictCut c751 := physical c751 f751 t751 check751
theorem check756 : FifthStrict.CornerKernel.rawCheck f756 t756 c756.box = true := check_of_batch batchCheckOK 6 rfl
theorem area756 : StrictCut c756 := physical c756 f756 t756 check756
theorem check785 : FifthStrict.CornerKernel.rawCheck f785 t785 c785.box = true := check_of_batch batchCheckOK 7 rfl
theorem area785 : StrictCut c785 := physical c785 f785 t785 check785
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area681
  · exact area694
  · exact area699
  · exact area711
  · exact area712
  · exact area751
  · exact area756
  · exact area785
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0038
