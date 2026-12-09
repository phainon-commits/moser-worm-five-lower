import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0358
def c31000 : Cut := ⟨31000,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f31000 : AnnotatedLeaf := [⟨⟨19084571811284247,[2, 10, 1, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9787449403392405,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27342344273799490,[2, 10, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15843228549451791,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31000 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) .done .done))
def c31078 : Cut := ⟨31078,[(61310060517579817,62489100142917890),(334257733783343802,339563412097365133),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1614540466412324,-1076360310941549)]⟩
def f31078 : AnnotatedLeaf := [⟨⟨12791880902121546,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7376403596543625,[0, 9, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨35995643572181849,[2, 7, 10, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15893665967080914,[2, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t31078 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done .done) .done)
def c31139 : Cut := ⟨31139,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-9518938776799475,-8839014578456656),(0,538180155470774),(-10878787173485114,-5439393586742557),(-3220991026742008,0),(-5439393586742557,0),(-3704968018825572,0)]⟩
def f31139 : AnnotatedLeaf := [⟨⟨32297929267055749,[2, 7, 10, 1, 3, 4, 12, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨5455222046079304,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18542941105865373,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15761501618927508,[0, 6, 2, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t31139 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done .done))
def c31319 : Cut := ⟨31319,[(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,14148475504056880),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f31319 : AnnotatedLeaf := [⟨⟨7980267498948106,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21401914491930454,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14006599732743141,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨28668812314306233,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t31319 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done .done))
def c31339 : Cut := ⟨31339,[(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,-1297334290546079),(0,5439393586742556),(-4305441243766195,0)]⟩
def f31339 : AnnotatedLeaf := [⟨⟨22337194946550206,[0, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29944846350109854,[0, 6, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11007821849042513,[2, 7, 1, 3, 4, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨8767730892225361,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩]
def t31339 : CornerProof.Search := (.branch (0,1) (.branch (0,3) .done .done) .done)
def c31352 : Cut := ⟨31352,[(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(3537118876014220,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-10225422953944712,-9687242798473938),(0,5439393586742556),(-2152720621883098,0)]⟩
def f31352 : AnnotatedLeaf := [⟨⟨30711876163273693,[0, 9, 7, 1, 3, 5, 4, 12]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨655189509799787,[2, 10, 11, 5, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨30293105097260137,[0, 2, 10, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10397423267594317,[0, 9, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31352 : CornerProof.Search := (.branch (0,1) (.branch (0,3) .done .done) .done)
def c31372 : Cut := ⟨31372,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f31372 : AnnotatedLeaf := [⟨⟨1531109804603496,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24906564752324625,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27664585158154173,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17955334322845640,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31372 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
def c31432 : Cut := ⟨31432,[(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31432 : AnnotatedLeaf := [⟨⟨3878183522138456,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8849755429380752,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨41958923789864678,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17370731296544047,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31432 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) .done .done))
def cuts : List Cut := [c31000,c31078,c31139,c31319,c31339,c31352,c31372,c31432]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31000,t31000,c31000.box),(f31078,t31078,c31078.box),(f31139,t31139,c31139.box),(f31319,t31319,c31319.box),(f31339,t31339,c31339.box),(f31352,t31352,c31352.box),(f31372,t31372,c31372.box),(f31432,t31432,c31432.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31000 : FifthStrict.CornerKernel.rawCheck f31000 t31000 c31000.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31000 : StrictCut c31000 := physical c31000 f31000 t31000 check31000
theorem check31078 : FifthStrict.CornerKernel.rawCheck f31078 t31078 c31078.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31078 : StrictCut c31078 := physical c31078 f31078 t31078 check31078
theorem check31139 : FifthStrict.CornerKernel.rawCheck f31139 t31139 c31139.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31139 : StrictCut c31139 := physical c31139 f31139 t31139 check31139
theorem check31319 : FifthStrict.CornerKernel.rawCheck f31319 t31319 c31319.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31319 : StrictCut c31319 := physical c31319 f31319 t31319 check31319
theorem check31339 : FifthStrict.CornerKernel.rawCheck f31339 t31339 c31339.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31339 : StrictCut c31339 := physical c31339 f31339 t31339 check31339
theorem check31352 : FifthStrict.CornerKernel.rawCheck f31352 t31352 c31352.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31352 : StrictCut c31352 := physical c31352 f31352 t31352 check31352
theorem check31372 : FifthStrict.CornerKernel.rawCheck f31372 t31372 c31372.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31372 : StrictCut c31372 := physical c31372 f31372 t31372 check31372
theorem check31432 : FifthStrict.CornerKernel.rawCheck f31432 t31432 c31432.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31432 : StrictCut c31432 := physical c31432 f31432 t31432 check31432
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31000
  · exact area31078
  · exact area31139
  · exact area31319
  · exact area31339
  · exact area31352
  · exact area31372
  · exact area31432
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0358
