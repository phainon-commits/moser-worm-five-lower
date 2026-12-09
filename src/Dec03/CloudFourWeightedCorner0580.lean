import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0580
def c19236 : Cut := ⟨19236,[(58951981266903670,60131020892241743),(328952055469322472,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-6799241983428197),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]⟩
def f19236 : AnnotatedLeaf := [⟨⟨667874745482195,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18412246572621487,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7365951145501669,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15056394210202757,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30555127364119825,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19236 : CornerProof.Search := (.branch (0,1) .done (.branch (1,3) .done (.branch (2,1) .done .done)))
def c19246 : Cut := ⟨19246,[(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19246 : AnnotatedLeaf := [⟨⟨15428826175401970,[0, 7, 2, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨14410470499297052,[0, 9, 7, 2, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨10832245955297304,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14843423292436625,[0, 7, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16542628115494982,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t19246 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done))
def c19264 : Cut := ⟨19264,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]⟩
def f19264 : AnnotatedLeaf := [⟨⟨2534636246577656,[0, 9, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3191690607566335,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35320494648577168,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨13089975543343367,[2, 7, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17920796991863408,[2, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t19264 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))
def c19269 : Cut := ⟨19269,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(4421398595017775,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f19269 : AnnotatedLeaf := [⟨⟨2534636246577656,[0, 9, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3191690607566335,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35320494648577168,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨13089975543343367,[2, 7, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17920796991863408,[2, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t19269 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))
def c19390 : Cut := ⟨19390,[(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19390 : AnnotatedLeaf := [⟨⟨19096503107705048,[5, 12, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨30218163644486729,[5, 0, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4190493744777792,[5, 12, 2, 10, 1, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6476123301827155,[5, 12, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨12076310239131210,[4, 12, 0, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t19390 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) .done (.branch (2,0) .done .done)))
def c19391 : Cut := ⟨19391,[(9432317002704587,11790396253380733),(297117985585194491,311266461089251372),(5305678314021330,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19391 : AnnotatedLeaf := [⟨⟨19096503107705048,[5, 12, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨30218163644486729,[5, 0, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4190493744777792,[5, 12, 2, 10, 1, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6476123301827155,[5, 12, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨12076310239131210,[4, 12, 0, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t19391 : CornerProof.Search := (.branch (1,3) .done (.branch (0,0) .done (.branch (2,0) .done .done)))
def c19399 : Cut := ⟨19399,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f19399 : AnnotatedLeaf := [⟨⟨3772785596142334,[0, 6, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4059188951710810,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨865931743185754,[0, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39549277093146460,[0, 9, 6, 7, 10, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23810410653742576,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t19399 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)
def c19464 : Cut := ⟨19464,[(62489100142917890,63668139768255964),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(12238635570170752,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,9518938776799473),(-10763603109415486,-10225422953944712),(0,5439393586742556),(-4305441243766195,0)]⟩
def f19464 : AnnotatedLeaf := [⟨⟨18084801156757642,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2243373614811234,[2, 10, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨23783904147470947,[0, 9, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4135209141019261,[7, 10, 11, 5, 4, 0, 9]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨23810305977868849,[7, 10, 11, 5, 12, 0]⟩,.terminal⟩]
def t19464 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done (.branch (0,0) .done .done)) .done)
def cuts : List Cut := [c19236,c19246,c19264,c19269,c19390,c19391,c19399,c19464]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19236,t19236,c19236.box),(f19246,t19246,c19246.box),(f19264,t19264,c19264.box),(f19269,t19269,c19269.box),(f19390,t19390,c19390.box),(f19391,t19391,c19391.box),(f19399,t19399,c19399.box),(f19464,t19464,c19464.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19236 : FifthStrict.CornerKernel.rawCheck f19236 t19236 c19236.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19236 : StrictCut c19236 := physical c19236 f19236 t19236 check19236
theorem check19246 : FifthStrict.CornerKernel.rawCheck f19246 t19246 c19246.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19246 : StrictCut c19246 := physical c19246 f19246 t19246 check19246
theorem check19264 : FifthStrict.CornerKernel.rawCheck f19264 t19264 c19264.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19264 : StrictCut c19264 := physical c19264 f19264 t19264 check19264
theorem check19269 : FifthStrict.CornerKernel.rawCheck f19269 t19269 c19269.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19269 : StrictCut c19269 := physical c19269 f19269 t19269 check19269
theorem check19390 : FifthStrict.CornerKernel.rawCheck f19390 t19390 c19390.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19390 : StrictCut c19390 := physical c19390 f19390 t19390 check19390
theorem check19391 : FifthStrict.CornerKernel.rawCheck f19391 t19391 c19391.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19391 : StrictCut c19391 := physical c19391 f19391 t19391 check19391
theorem check19399 : FifthStrict.CornerKernel.rawCheck f19399 t19399 c19399.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19399 : StrictCut c19399 := physical c19399 f19399 t19399 check19399
theorem check19464 : FifthStrict.CornerKernel.rawCheck f19464 t19464 c19464.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19464 : StrictCut c19464 := physical c19464 f19464 t19464 check19464
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19236
  · exact area19246
  · exact area19264
  · exact area19269
  · exact area19390
  · exact area19391
  · exact area19399
  · exact area19464
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0580
