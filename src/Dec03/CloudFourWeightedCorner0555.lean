import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0555
def c31039 : Cut := ⟨31039,[(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098),(-9518938776799475,-6799241983428197),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]⟩
def f31039 : AnnotatedLeaf := [⟨⟨15322385234933761,[9, 2, 7, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨22833556859946234,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨15094969162307051,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨18806682780740889,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31039 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (1,3) .done .done)) .done)
def c31073 : Cut := ⟨31073,[(61310060517579817,62489100142917890),(334257733783343802,339563412097365133),(5305678314021330,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-2152720621883098,-1076360310941549)]⟩
def f31073 : AnnotatedLeaf := [⟨⟨7023691120649190,[2, 10, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31354001230295905,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12939835475714812,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20740066211268027,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31073 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done (.branch (1,3) .done .done)) .done)
def c31083 : Cut := ⟨31083,[(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2959990855089260),(-5439393586742557,-2719696793371279),(-4574531321501583,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f31083 : AnnotatedLeaf := [⟨⟨53975184905061976,[2, 7, 10, 1, 11, 3, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2367768224665978,[2, 7, 1, 11, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5104686350666757,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10609954557533223,[0, 9, 2, 7, 1, 11, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩]
def t31083 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c31189 : Cut := ⟨31189,[(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(0,14148475504056880),(0,5439393586742556),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]⟩
def f31189 : AnnotatedLeaf := [⟨⟨1366181359847828,[2, 7, 1, 8, 5, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨14396351274897706,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨7025078596647469,[0, 6, 2, 7, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨49269982806534930,[2, 7, 1, 8, 5, 0, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t31189 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c31235 : Cut := ⟨31235,[(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31235 : AnnotatedLeaf := [⟨⟨14753232924105634,[0, 6, 2, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨40984213181277396,[0, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5736486758730557,[0, 9, 2, 7, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10583661173814347,[0, 9, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t31235 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (2,3) .done .done) .done))
def c31343 : Cut := ⟨31343,[(66026219018932111,70742377520284405),(309497901651244261,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f31343 : AnnotatedLeaf := [⟨⟨6515927772658518,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23032658909802056,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23976735817551183,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18532271537916177,[0, 6, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t31343 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (1,1) .done .done)))
def c31424 : Cut := ⟨31424,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-3917847768891823,0),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f31424 : AnnotatedLeaf := [⟨⟨29273059916022562,[2, 7, 1, 9, 4, 11, 0, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1092716087751465,[2, 7, 1, 4, 11, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨545095738943376,[2, 1, 9, 5, 11, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨41146722295210531,[2, 12, 1, 8, 4, 11, 0, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t31424 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def c31448 : Cut := ⟨31448,[(61310060517579817,66026219018932111),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-4305441243766195,-4036351166030808),(0,339962099171409),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31448 : AnnotatedLeaf := [⟨⟨7666224002941781,[0, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27099966882922686,[0, 2, 7, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨7717128874077093,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29574274277986374,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t31448 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) (.branch (2,0) .done .done) .done))
def cuts : List Cut := [c31039,c31073,c31083,c31189,c31235,c31343,c31424,c31448]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31039,t31039,c31039.box),(f31073,t31073,c31073.box),(f31083,t31083,c31083.box),(f31189,t31189,c31189.box),(f31235,t31235,c31235.box),(f31343,t31343,c31343.box),(f31424,t31424,c31424.box),(f31448,t31448,c31448.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31039 : FifthStrict.CornerKernel.rawCheck f31039 t31039 c31039.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31039 : StrictCut c31039 := physical c31039 f31039 t31039 check31039
theorem check31073 : FifthStrict.CornerKernel.rawCheck f31073 t31073 c31073.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31073 : StrictCut c31073 := physical c31073 f31073 t31073 check31073
theorem check31083 : FifthStrict.CornerKernel.rawCheck f31083 t31083 c31083.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31083 : StrictCut c31083 := physical c31083 f31083 t31083 check31083
theorem check31189 : FifthStrict.CornerKernel.rawCheck f31189 t31189 c31189.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31189 : StrictCut c31189 := physical c31189 f31189 t31189 check31189
theorem check31235 : FifthStrict.CornerKernel.rawCheck f31235 t31235 c31235.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31235 : StrictCut c31235 := physical c31235 f31235 t31235 check31235
theorem check31343 : FifthStrict.CornerKernel.rawCheck f31343 t31343 c31343.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31343 : StrictCut c31343 := physical c31343 f31343 t31343 check31343
theorem check31424 : FifthStrict.CornerKernel.rawCheck f31424 t31424 c31424.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31424 : StrictCut c31424 := physical c31424 f31424 t31424 check31424
theorem check31448 : FifthStrict.CornerKernel.rawCheck f31448 t31448 c31448.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31448 : StrictCut c31448 := physical c31448 f31448 t31448 check31448
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31039
  · exact area31073
  · exact area31083
  · exact area31189
  · exact area31235
  · exact area31343
  · exact area31424
  · exact area31448
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0555
