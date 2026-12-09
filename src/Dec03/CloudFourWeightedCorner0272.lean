import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0272
def c15243 : Cut := ⟨15243,[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,14148475504056880),(0,5439393586742556),(-2690900777353873,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15243 : AnnotatedLeaf := [⟨⟨32953448729233826,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨28273616763260859,[0, 2, 1, 5]⟩,.terminal⟩,⟨⟨10830528545433250,[7, 1, 3, 4, 0, 6]⟩,.terminal⟩]
def t15243 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c15246 : Cut := ⟨15246,[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,14148475504056880),(0,5439393586742556),(-3229080932824647,-2690900777353873),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15246 : AnnotatedLeaf := [⟨⟨1172076430714761,[0, 6, 2, 11, 5]⟩,.terminal⟩,⟨⟨28375352718555188,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨42510164888657985,[0, 6, 2, 1, 4]⟩,.terminal⟩]
def t15246 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c15247 : Cut := ⟨15247,[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,14148475504056880),(0,5439393586742556),(-2690900777353873,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15247 : AnnotatedLeaf := [⟨⟨2894895970190433,[0, 6, 7, 1, 4]⟩,.terminal⟩,⟨⟨35658734292027895,[0, 6, 2, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33503963775709607,[0, 6, 2, 1, 5]⟩,.terminal⟩]
def t15247 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c15252 : Cut := ⟨15252,[(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(4079545190056917,5439393586742556),(-10580071696824943,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f15252 : AnnotatedLeaf := [⟨⟨31284510368530692,[0, 2, 7, 10, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13208837269688665,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27564246399708577,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t15252 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done .done) .done)
def c15301 : Cut := ⟨15301,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f15301 : AnnotatedLeaf := [⟨⟨22348450891827734,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨22734294520474333,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨26974848625625867,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t15301 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done .done))
def c15324 : Cut := ⟨15324,[(69563337894946331,70742377520284405),(344869090411386463,345311230270888240),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f15324 : AnnotatedLeaf := [⟨⟨11455983117964522,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨51017269041490958,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨9584341878472454,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t15324 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c15384 : Cut := ⟨15384,[(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f15384 : AnnotatedLeaf := [⟨⟨8070390508272095,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10758797228181125,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨53228406301474714,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t15384 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c15549 : Cut := ⟨15549,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f15549 : AnnotatedLeaf := [⟨⟨8915253035257402,[0, 2, 1, 7, 10]⟩,.terminal⟩,⟨⟨49440195138848512,[0, 5, 3, 7, 10]⟩,.terminal⟩,⟨⟨13702145863822020,[0, 5, 12, 3, 7, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t15549 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def cuts : List Cut := [c15243,c15246,c15247,c15252,c15301,c15324,c15384,c15549]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15243,t15243,c15243.box),(f15246,t15246,c15246.box),(f15247,t15247,c15247.box),(f15252,t15252,c15252.box),(f15301,t15301,c15301.box),(f15324,t15324,c15324.box),(f15384,t15384,c15384.box),(f15549,t15549,c15549.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15243 : FifthStrict.CornerKernel.rawCheck f15243 t15243 c15243.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15243 : StrictCut c15243 := physical c15243 f15243 t15243 check15243
theorem check15246 : FifthStrict.CornerKernel.rawCheck f15246 t15246 c15246.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15246 : StrictCut c15246 := physical c15246 f15246 t15246 check15246
theorem check15247 : FifthStrict.CornerKernel.rawCheck f15247 t15247 c15247.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15247 : StrictCut c15247 := physical c15247 f15247 t15247 check15247
theorem check15252 : FifthStrict.CornerKernel.rawCheck f15252 t15252 c15252.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15252 : StrictCut c15252 := physical c15252 f15252 t15252 check15252
theorem check15301 : FifthStrict.CornerKernel.rawCheck f15301 t15301 c15301.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15301 : StrictCut c15301 := physical c15301 f15301 t15301 check15301
theorem check15324 : FifthStrict.CornerKernel.rawCheck f15324 t15324 c15324.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15324 : StrictCut c15324 := physical c15324 f15324 t15324 check15324
theorem check15384 : FifthStrict.CornerKernel.rawCheck f15384 t15384 c15384.box = true := check_of_batch batchCheckOK 6 rfl
theorem area15384 : StrictCut c15384 := physical c15384 f15384 t15384 check15384
theorem check15549 : FifthStrict.CornerKernel.rawCheck f15549 t15549 c15549.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15549 : StrictCut c15549 := physical c15549 f15549 t15549 check15549
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15243
  · exact area15246
  · exact area15247
  · exact area15252
  · exact area15301
  · exact area15324
  · exact area15384
  · exact area15549
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0272
