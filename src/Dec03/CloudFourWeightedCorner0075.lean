import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0075
def c31246 : Cut := ⟨31246,[(61310060517579817,62489100142917890),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31246 : AnnotatedLeaf := [⟨⟨24196192000191091,[0, 9, 2, 7, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22454274458364877,[0, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25407127579371967,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal)))⟩]
def t31246 : CornerProof.Search := (.branch (2,3) .done .done)
def c31252 : Cut := ⟨31252,[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,10611356628042660),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31252 : AnnotatedLeaf := [⟨⟨30297303635327456,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15546946385684688,[0, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26213344016915790,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t31252 : CornerProof.Search := (.branch (1,0) .done .done)
def c31306 : Cut := ⟨31306,[(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]⟩
def f31306 : AnnotatedLeaf := [⟨⟨25005483208541042,[2, 7, 1, 11, 5, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6717287531050737,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨40334823298336156,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31306 : CornerProof.Search := (.branch (2,3) .done .done)
def c31416 : Cut := ⟨31416,[(4716158501352293,9432317002704587),(318340698841279812,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]⟩
def f31416 : AnnotatedLeaf := [⟨⟨2935180704886059,[2, 1, 9, 8, 5, 0]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨51313569270673841,[5, 11, 2, 7, 12, 1, 9, 8]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨17808844062368035,[4, 11, 0, 7, 1, 9]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩]
def t31416 : CornerProof.Search := (.branch (1,0) .done .done)
def c31469 : Cut := ⟨31469,[(66026219018932111,70742377520284405),(311266461089251372,339563412097365133),(14148475504056880,21222713256085320),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-4793230082574364),(5439393586742556,8159090380113834),(-2152720621883098,0)]⟩
def f31469 : AnnotatedLeaf := [⟨⟨38369475983784922,[0, 9, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20200771757163050,[0, 6, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13487346296979963,[0, 9, 6, 7, 10, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31469 : CornerProof.Search := (.branch (2,3) .done .done)
def c31490 : Cut := ⟨31490,[(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(212227132560853208,226375608064910089),(0,10878787173485113),(-4305441243766195,0),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(4305441243766194,8610882487532388)]⟩
def f31490 : AnnotatedLeaf := [⟨⟨11491228948622653,[0, 7, 9, 5, 10]⟩,.terminal⟩,⟨⟨32779656332823073,[0, 2, 1, 5, 10]⟩,.terminal⟩,⟨⟨27786708756482208,[0, 6, 7, 1, 3, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t31490 : CornerProof.Search := (.branch (2,1) .done .done)
def c31502 : Cut := ⟨31502,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-5439393586742557),(-8610882487532389,-4479014296860695),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]⟩
def f31502 : AnnotatedLeaf := [⟨⟨12121211415646470,[9, 2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨24074794385591380,[9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35861588236690084,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t31502 : CornerProof.Search := (.branch (2,1) .done .done)
def c31503 : Cut := ⟨31503,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f31503 : AnnotatedLeaf := [⟨⟨15132936020375259,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17814393289742490,[0, 9, 6, 2, 1, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨39110264727810186,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t31503 : CornerProof.Search := (.branch (0,3) .done .done)
def cuts : List Cut := [c31246,c31252,c31306,c31416,c31469,c31490,c31502,c31503]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31246,t31246,c31246.box),(f31252,t31252,c31252.box),(f31306,t31306,c31306.box),(f31416,t31416,c31416.box),(f31469,t31469,c31469.box),(f31490,t31490,c31490.box),(f31502,t31502,c31502.box),(f31503,t31503,c31503.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31246 : FifthStrict.CornerKernel.rawCheck f31246 t31246 c31246.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31246 : StrictCut c31246 := physical c31246 f31246 t31246 check31246
theorem check31252 : FifthStrict.CornerKernel.rawCheck f31252 t31252 c31252.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31252 : StrictCut c31252 := physical c31252 f31252 t31252 check31252
theorem check31306 : FifthStrict.CornerKernel.rawCheck f31306 t31306 c31306.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31306 : StrictCut c31306 := physical c31306 f31306 t31306 check31306
theorem check31416 : FifthStrict.CornerKernel.rawCheck f31416 t31416 c31416.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31416 : StrictCut c31416 := physical c31416 f31416 t31416 check31416
theorem check31469 : FifthStrict.CornerKernel.rawCheck f31469 t31469 c31469.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31469 : StrictCut c31469 := physical c31469 f31469 t31469 check31469
theorem check31490 : FifthStrict.CornerKernel.rawCheck f31490 t31490 c31490.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31490 : StrictCut c31490 := physical c31490 f31490 t31490 check31490
theorem check31502 : FifthStrict.CornerKernel.rawCheck f31502 t31502 c31502.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31502 : StrictCut c31502 := physical c31502 f31502 t31502 check31502
theorem check31503 : FifthStrict.CornerKernel.rawCheck f31503 t31503 c31503.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31503 : StrictCut c31503 := physical c31503 f31503 t31503 check31503
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31246
  · exact area31252
  · exact area31306
  · exact area31416
  · exact area31469
  · exact area31490
  · exact area31502
  · exact area31503
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0075
