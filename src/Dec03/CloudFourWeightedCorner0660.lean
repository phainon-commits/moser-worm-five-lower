import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0660
def c30462 : Cut := ⟨30462,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-7097562044041084,0),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291)]⟩
def f30462 : AnnotatedLeaf := [⟨⟨46478705030840302,[11, 0, 6, 2, 7, 1, 10]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25578889007087633,[11, 0, 6, 2, 1, 8, 10]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t30462 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done (.branch (2,1) (.branch (0,1) .done .done) .done)))
def c30545 : Cut := ⟨30545,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(0,10878787173485113),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(0,5439393586742556),(0,8610882487532388)]⟩
def f30545 : AnnotatedLeaf := [⟨⟨46161867285452374,[0, 8, 2, 12, 1, 3, 7, 10]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨25895726752475561,[0, 8, 5, 1, 7, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t30545 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (0,0) (.branch (1,0) .done .done) .done) .done))
def c30634 : Cut := ⟨30634,[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(7534522176590839,8072702332061613),(-16658142859399081,-16318180760227671),(8610882487532388,9687242798473936),(-5439393586742557,-4079545190056918),(355318157928843,2152720621883097)]⟩
def f30634 : AnnotatedLeaf := [⟨⟨21800167662863639,[7, 0, 9, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨50257426375064296,[0, 9, 2, 5, 1, 11, 4, 7]⟩,.terminal⟩]
def t30634 : CornerProof.Search := (.branch (2,3) (.branch (2,0) (.branch (1,1) .done (.branch (2,1) .done .done)) .done) .done)
def c30954 : Cut := ⟨30954,[(9432317002704587,14148475504056880),(155633230544625685,162707468296654125),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(10763603109415485,12552827036446434),(0,2719696793371278),(2152720621883097,3229080932824645)]⟩
def f30954 : AnnotatedLeaf := [⟨⟨8348490523450796,[0, 2, 1, 11, 6, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨63709103514477139,[0, 9, 8, 3, 1, 11, 6, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩]
def t30954 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done (.branch (0,3) .done .done))) .done)
def c31163 : Cut := ⟨31163,[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-106525623570030),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]⟩
def f31163 : AnnotatedLeaf := [⟨⟨41425999371187843,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30631594666740092,[9, 6, 2, 1, 11, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t31163 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) (.branch (2,3) (.branch (0,1) .done .done) .done) .done))
def c31526 : Cut := ⟨31526,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]⟩
def f31526 : AnnotatedLeaf := [⟨⟨39354629611245745,[4, 9, 6, 2, 1, 11, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32702964426682190,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31526 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done (.branch (0,3) .done (.branch (2,0) .done .done))) .done)
def c31597 : Cut := ⟨31597,[(74279496396298625,75458536021636699),(350174768725407793,351943328163414903),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(-10692111167490756,-8610882487532389),(-16998104958570491,-16318180760227671),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def f31597 : AnnotatedLeaf := [⟨⟨41413158203527125,[0, 6, 2, 10, 1, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨30644435834400810,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t31597 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done (.branch (2,3) .done (.branch (1,0) .done .done))) .done)
def c31744 : Cut := ⟨31744,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-580855544963796),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f31744 : AnnotatedLeaf := [⟨⟨38639764811654724,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33417829226273211,[4, 0, 6, 2, 1, 11, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t31744 : CornerProof.Search := (.branch (1,3) (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done) .done)
def cuts : List Cut := [c30462,c30545,c30634,c30954,c31163,c31526,c31597,c31744]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30462,t30462,c30462.box),(f30545,t30545,c30545.box),(f30634,t30634,c30634.box),(f30954,t30954,c30954.box),(f31163,t31163,c31163.box),(f31526,t31526,c31526.box),(f31597,t31597,c31597.box),(f31744,t31744,c31744.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30462 : FifthStrict.CornerKernel.rawCheck f30462 t30462 c30462.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30462 : StrictCut c30462 := physical c30462 f30462 t30462 check30462
theorem check30545 : FifthStrict.CornerKernel.rawCheck f30545 t30545 c30545.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30545 : StrictCut c30545 := physical c30545 f30545 t30545 check30545
theorem check30634 : FifthStrict.CornerKernel.rawCheck f30634 t30634 c30634.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30634 : StrictCut c30634 := physical c30634 f30634 t30634 check30634
theorem check30954 : FifthStrict.CornerKernel.rawCheck f30954 t30954 c30954.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30954 : StrictCut c30954 := physical c30954 f30954 t30954 check30954
theorem check31163 : FifthStrict.CornerKernel.rawCheck f31163 t31163 c31163.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31163 : StrictCut c31163 := physical c31163 f31163 t31163 check31163
theorem check31526 : FifthStrict.CornerKernel.rawCheck f31526 t31526 c31526.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31526 : StrictCut c31526 := physical c31526 f31526 t31526 check31526
theorem check31597 : FifthStrict.CornerKernel.rawCheck f31597 t31597 c31597.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31597 : StrictCut c31597 := physical c31597 f31597 t31597 check31597
theorem check31744 : FifthStrict.CornerKernel.rawCheck f31744 t31744 c31744.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31744 : StrictCut c31744 := physical c31744 f31744 t31744 check31744
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30462
  · exact area30545
  · exact area30634
  · exact area30954
  · exact area31163
  · exact area31526
  · exact area31597
  · exact area31744
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0660
