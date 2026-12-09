import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0909
def c10620 : Cut := ⟨10620,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f10620 : AnnotatedLeaf := [⟨⟨1941159741960522,[0, 6, 2, 7, 10, 1, 3, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨70116434295967413,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t10620 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)))
def c10770 : Cut := ⟨10770,[(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12852915210273028),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f10770 : AnnotatedLeaf := [⟨⟨17250048877761356,[5, 9, 2, 1, 11, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨54807545160166579,[5, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t10770 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done .done)) .done) .done)) .done)
def c11075 : Cut := ⟨11075,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11075 : AnnotatedLeaf := [⟨⟨33250904350919837,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨38806689687008098,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩]
def t11075 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,3) (.branch (2,1) .done (.branch (0,1) (.branch (1,1) .done .done) .done)) .done) .done))
def c11356 : Cut := ⟨11356,[(62489100142917890,63668139768255964),(316572139403272702,318340698841279812),(6189958033024885,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f11356 : AnnotatedLeaf := [⟨⟨58066512052176050,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨13991081985751885,[0, 9, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t11356 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (1,1) .done (.branch (2,3) (.branch (0,0) (.branch (1,3) .done .done) .done) .done))) .done)
def c11677 : Cut := ⟨11677,[(68384298269608258,69563337894946331),(339563412097365133,341331971535372243),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f11677 : AnnotatedLeaf := [⟨⟨36798633908528178,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨35258960129399757,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11677 : CornerProof.Search := (.branch (0,1) (.branch (1,0) (.branch (2,3) .done (.branch (1,1) .done (.branch (2,0) .done (.branch (0,0) .done .done)))) .done) .done)
def c11691 : Cut := ⟨11691,[(69563337894946331,70742377520284405),(346637649849393573,348406209287400683),(0,3537118876014220),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2228879013597723)]⟩
def f11691 : AnnotatedLeaf := [⟨⟨9313428320846685,[0, 6, 2, 7, 1, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨62744165717081250,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t11691 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,0) .done (.branch (2,1) (.branch (0,3) .done (.branch (1,3) .done .done)) .done)) .done))
def c12350 : Cut := ⟨12350,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5919981710178518),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f12350 : AnnotatedLeaf := [⟨⟨10910693123203603,[0, 9, 6, 2, 10, 1, 11, 3, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨61146900914724332,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12350 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,1) .done (.branch (2,3) (.branch (1,0) .done (.branch (2,0) .done .done)) .done)) .done))
def c12358 : Cut := ⟨12358,[(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-5381801554707744),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f12358 : AnnotatedLeaf := [⟨⟨26351319033288486,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨45706275004639449,[2, 7, 10, 1, 11, 3, 5, 4, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t12358 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) (.branch (0,1) (.branch (2,1) .done (.branch (2,0) (.branch (1,3) .done .done) .done)) .done) .done))
def cuts : List Cut := [c10620,c10770,c11075,c11356,c11677,c11691,c12350,c12358]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10620,t10620,c10620.box),(f10770,t10770,c10770.box),(f11075,t11075,c11075.box),(f11356,t11356,c11356.box),(f11677,t11677,c11677.box),(f11691,t11691,c11691.box),(f12350,t12350,c12350.box),(f12358,t12358,c12358.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10620 : FifthStrict.CornerKernel.rawCheck f10620 t10620 c10620.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10620 : StrictCut c10620 := physical c10620 f10620 t10620 check10620
theorem check10770 : FifthStrict.CornerKernel.rawCheck f10770 t10770 c10770.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10770 : StrictCut c10770 := physical c10770 f10770 t10770 check10770
theorem check11075 : FifthStrict.CornerKernel.rawCheck f11075 t11075 c11075.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11075 : StrictCut c11075 := physical c11075 f11075 t11075 check11075
theorem check11356 : FifthStrict.CornerKernel.rawCheck f11356 t11356 c11356.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11356 : StrictCut c11356 := physical c11356 f11356 t11356 check11356
theorem check11677 : FifthStrict.CornerKernel.rawCheck f11677 t11677 c11677.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11677 : StrictCut c11677 := physical c11677 f11677 t11677 check11677
theorem check11691 : FifthStrict.CornerKernel.rawCheck f11691 t11691 c11691.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11691 : StrictCut c11691 := physical c11691 f11691 t11691 check11691
theorem check12350 : FifthStrict.CornerKernel.rawCheck f12350 t12350 c12350.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12350 : StrictCut c12350 := physical c12350 f12350 t12350 check12350
theorem check12358 : FifthStrict.CornerKernel.rawCheck f12358 t12358 c12358.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12358 : StrictCut c12358 := physical c12358 f12358 t12358 check12358
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10620
  · exact area10770
  · exact area11075
  · exact area11356
  · exact area11677
  · exact area11691
  · exact area12350
  · exact area12358
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0909
