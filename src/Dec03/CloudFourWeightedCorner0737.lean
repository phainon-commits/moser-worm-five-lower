import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0737
def c12351 : Cut := ⟨12351,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f12351 : AnnotatedLeaf := [⟨⟨5695406940542316,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20350340480128478,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5762891255259439,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨35724654596666424,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4524300765331276,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t12351 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done (.branch (0,3) .done .done))) .done)
def c12419 : Cut := ⟨12419,[(16506554754733027,18864634005409174),(431528502873734856,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,16352719406201930),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f12419 : AnnotatedLeaf := [⟨⟨3977781748768244,[8, 0, 2, 1, 11, 7]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5325954762926482,[4, 0, 2, 6, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨60214111312834606,[4, 0, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1196011514691975,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨1343734698706627,[8, 0, 2, 6, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t12419 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (0,3) (.branch (1,0) .done .done) .done)) .done)
def c12482 : Cut := ⟨12482,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f12482 : AnnotatedLeaf := [⟨⟨404469003110084,[0, 9, 5, 1, 3, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨204025240853275,[0, 2, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨489680350651666,[0, 2, 10, 1, 7]⟩,.terminal⟩,⟨⟨48175224773471229,[0, 5, 1, 3, 4]⟩,.terminal⟩,⟨⟨22784194669841680,[0, 2, 1, 3, 7]⟩,.terminal⟩]
def t12482 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,0) (.branch (0,3) .done .done) .done)) .done)
def c12823 : Cut := ⟨12823,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f12823 : AnnotatedLeaf := [⟨⟨4153879984210429,[2, 10, 1, 8, 4, 0, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨175233404176323,[9, 6, 2, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨26318751522799134,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3468888677840463,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨37940840448901585,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩]
def t12823 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) .done (.branch (0,1) .done (.branch (2,1) .done .done))))
def c13272 : Cut := ⟨13272,[(56593902016227524,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,5305678314021330),(10878787173485113,16318180760227669),(-8610882487532389,-4380401317691969),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-1614540466412324,-1076360310941549)]⟩
def f13272 : AnnotatedLeaf := [⟨⟨2620297807346489,[0, 8, 1, 4, 12]⟩,.terminal⟩,⟨⟨5109142747460890,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨7610174716385145,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨52843018456710825,[0, 7, 8, 1, 11, 6, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3874960310024585,[0, 7, 8, 10, 3, 6, 12]⟩,(.rotate 5 .terminal)⟩]
def t13272 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (2,0) .done .done))) .done)
def c13377 : Cut := ⟨13377,[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f13377 : AnnotatedLeaf := [⟨⟨17814309685119096,[4, 12, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5961223940222495,[5, 9, 7, 10, 1, 8]⟩,.terminal⟩,⟨⟨5627637128009978,[5, 0, 7, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨25792693878811043,[2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16861729405765322,[5, 0, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t13377 : CornerProof.Search := (.branch (0,1) (.branch (1,0) (.branch (0,3) (.branch (0,0) .done .done) .done) .done) .done)
def c13496 : Cut := ⟨13496,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-11301783264886261,-10763603109415486),(-18017991256084720,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f13496 : AnnotatedLeaf := [⟨⟨1849273050964861,[4, 6, 2, 1, 11, 8, 5]⟩,(.rotate 2 .terminal)⟩,⟨⟨31677535359955371,[4, 6, 2, 7, 10, 1, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨26630886069024206,[4, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3799856629188852,[4, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8100042928794642,[4, 9, 6, 2, 7, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t13496 : CornerProof.Search := (.branch (0,0) .done (.branch (0,1) .done (.branch (0,3) (.branch (2,0) .done .done) .done)))
def c15354 : Cut := ⟨15354,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f15354 : AnnotatedLeaf := [⟨⟨1802639249600959,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨3335274947346913,[4, 0, 9, 6, 2, 7, 1]⟩,(.rotate 6 .terminal)⟩,⟨⟨47618683622463650,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9231217811808813,[4, 0, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10069778406707598,[0, 6, 2, 7, 1, 12, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t15354 : CornerProof.Search := (.branch (1,0) (.branch (2,0) (.branch (2,1) (.branch (2,3) .done .done) .done) .done) .done)
def cuts : List Cut := [c12351,c12419,c12482,c12823,c13272,c13377,c13496,c15354]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12351,t12351,c12351.box),(f12419,t12419,c12419.box),(f12482,t12482,c12482.box),(f12823,t12823,c12823.box),(f13272,t13272,c13272.box),(f13377,t13377,c13377.box),(f13496,t13496,c13496.box),(f15354,t15354,c15354.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12351 : FifthStrict.CornerKernel.rawCheck f12351 t12351 c12351.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12351 : StrictCut c12351 := physical c12351 f12351 t12351 check12351
theorem check12419 : FifthStrict.CornerKernel.rawCheck f12419 t12419 c12419.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12419 : StrictCut c12419 := physical c12419 f12419 t12419 check12419
theorem check12482 : FifthStrict.CornerKernel.rawCheck f12482 t12482 c12482.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12482 : StrictCut c12482 := physical c12482 f12482 t12482 check12482
theorem check12823 : FifthStrict.CornerKernel.rawCheck f12823 t12823 c12823.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12823 : StrictCut c12823 := physical c12823 f12823 t12823 check12823
theorem check13272 : FifthStrict.CornerKernel.rawCheck f13272 t13272 c13272.box = true := check_of_batch batchCheckOK 4 rfl
theorem area13272 : StrictCut c13272 := physical c13272 f13272 t13272 check13272
theorem check13377 : FifthStrict.CornerKernel.rawCheck f13377 t13377 c13377.box = true := check_of_batch batchCheckOK 5 rfl
theorem area13377 : StrictCut c13377 := physical c13377 f13377 t13377 check13377
theorem check13496 : FifthStrict.CornerKernel.rawCheck f13496 t13496 c13496.box = true := check_of_batch batchCheckOK 6 rfl
theorem area13496 : StrictCut c13496 := physical c13496 f13496 t13496 check13496
theorem check15354 : FifthStrict.CornerKernel.rawCheck f15354 t15354 c15354.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15354 : StrictCut c15354 := physical c15354 f15354 t15354 check15354
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12351
  · exact area12419
  · exact area12482
  · exact area12823
  · exact area13272
  · exact area13377
  · exact area13496
  · exact area15354
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0737
