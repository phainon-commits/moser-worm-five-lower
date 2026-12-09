import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0664
def c35271 : Cut := ⟨35271,[(74279496396298625,75458536021636699),(344869090411386463,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f35271 : AnnotatedLeaf := [⟨⟨58898980970132463,[0, 6, 2, 7, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13158613067795472,[0, 9, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t35271 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (2,1) (.branch (1,1) .done .done) .done) .done))
def c2425 : Cut := ⟨2425,[(61310060517579817,66026219018932111),(0,42445426512170641),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-12916323731298583,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f2425 : AnnotatedLeaf := [⟨⟨10692739715190808,[4, 9, 2, 1, 11]⟩,.terminal⟩,⟨⟨3367013792137815,[4, 0, 9, 2, 1, 11]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨57997840530599312,[2, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t2425 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,1) (.branch (2,0) .done .done) .done)) .done)
def c2653 : Cut := ⟨2653,[(58951981266903670,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,16318180760227669),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-11301783264886261),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f2653 : AnnotatedLeaf := [⟨⟨43846006325112369,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21193133449870675,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7018454262944890,[0, 9, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t2653 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done .done) .done)))
def c2654 : Cut := ⟨2654,[(56593902016227524,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(12238635570170752,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,6799241983428195),(-11301783264886261,-10763603109415486),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f2654 : AnnotatedLeaf := [⟨⟨17187555704352864,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14173362046164365,[0, 9, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40696676287410705,[7, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t2654 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done .done) .done)))
def c2686 : Cut := ⟨2686,[(56593902016227524,61310060517579817),(339563412097365133,396157314113592655),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-21757574346970227,-5439393586742557),(-17221764975064777,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f2686 : AnnotatedLeaf := [⟨⟨42506151208612479,[2, 10, 1, 4, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21960663992022513,[2, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7590778837292942,[0, 9, 2, 10, 1, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t2686 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (2,3) .done .done))))
def c2688 : Cut := ⟨2688,[(61310060517579817,66026219018932111),(339563412097365133,367860363105478894),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-11423576451481047,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f2688 : AnnotatedLeaf := [⟨⟨52164920520859922,[4, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7170525185863285,[2, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12722148331204727,[4, 0, 9, 2, 1]⟩,.terminal⟩]
def t2688 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done)) .done)
def c2720 : Cut := ⟨2720,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-3399620991714099,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f2720 : AnnotatedLeaf := [⟨⟨36876752410915824,[0, 9, 6, 2, 1, 11, 5, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨22018926519969850,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13161915107042260,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t2720 : CornerProof.Search := (.branch (2,1) (.branch (0,3) (.branch (2,3) (.branch (2,0) .done .done) .done) .done) .done)
def c2899 : Cut := ⟨2899,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f2899 : AnnotatedLeaf := [⟨⟨45459730595157025,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15693432700949956,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10904430741820954,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t2899 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (1,3) (.branch (2,1) .done .done) .done)))
def cuts : List Cut := [c35271,c2425,c2653,c2654,c2686,c2688,c2720,c2899]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f35271,t35271,c35271.box),(f2425,t2425,c2425.box),(f2653,t2653,c2653.box),(f2654,t2654,c2654.box),(f2686,t2686,c2686.box),(f2688,t2688,c2688.box),(f2720,t2720,c2720.box),(f2899,t2899,c2899.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check35271 : FifthStrict.CornerKernel.rawCheck f35271 t35271 c35271.box = true := check_of_batch batchCheckOK 0 rfl
theorem area35271 : StrictCut c35271 := physical c35271 f35271 t35271 check35271
theorem check2425 : FifthStrict.CornerKernel.rawCheck f2425 t2425 c2425.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2425 : StrictCut c2425 := physical c2425 f2425 t2425 check2425
theorem check2653 : FifthStrict.CornerKernel.rawCheck f2653 t2653 c2653.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2653 : StrictCut c2653 := physical c2653 f2653 t2653 check2653
theorem check2654 : FifthStrict.CornerKernel.rawCheck f2654 t2654 c2654.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2654 : StrictCut c2654 := physical c2654 f2654 t2654 check2654
theorem check2686 : FifthStrict.CornerKernel.rawCheck f2686 t2686 c2686.box = true := check_of_batch batchCheckOK 4 rfl
theorem area2686 : StrictCut c2686 := physical c2686 f2686 t2686 check2686
theorem check2688 : FifthStrict.CornerKernel.rawCheck f2688 t2688 c2688.box = true := check_of_batch batchCheckOK 5 rfl
theorem area2688 : StrictCut c2688 := physical c2688 f2688 t2688 check2688
theorem check2720 : FifthStrict.CornerKernel.rawCheck f2720 t2720 c2720.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2720 : StrictCut c2720 := physical c2720 f2720 t2720 check2720
theorem check2899 : FifthStrict.CornerKernel.rawCheck f2899 t2899 c2899.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2899 : StrictCut c2899 := physical c2899 f2899 t2899 check2899
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area35271
  · exact area2425
  · exact area2653
  · exact area2654
  · exact area2686
  · exact area2688
  · exact area2720
  · exact area2899
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0664
