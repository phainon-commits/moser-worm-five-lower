import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0747
def c21575 : Cut := ⟨21575,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-8159090380113836,-2719696793371279),(-4305441243766195,-108748600346100),(-2719696793371279,0),(0,1076360310941548)]⟩
def f21575 : AnnotatedLeaf := [⟨⟨22113726859780435,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30195948072072053,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨5854533959241688,[0, 2, 7, 10, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨230718400103873,[0, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13662666746729884,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t21575 : CornerProof.Search := (.branch (2,1) (.branch (0,3) (.branch (0,1) (.branch (1,3) .done .done) .done) .done) .done)
def c21665 : Cut := ⟨21665,[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-4843621399236970),(6799241983428195,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f21665 : AnnotatedLeaf := [⟨⟨4450389052890769,[0, 9, 2, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨3022690686654760,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨19277724406610604,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨15861059329350606,[0, 2, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29445730562421195,[0, 2, 10, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t21665 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (0,0) (.branch (0,3) .done .done) .done) .done))
def c21667 : Cut := ⟨21667,[(61310060517579817,63668139768255964),(311266461089251372,314803579965265592),(6189958033024885,7074237752028440),(13598483966856391,14958332363542030),(-5381801554707744,-5112711476972357),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f21667 : AnnotatedLeaf := [⟨⟨4162873636637490,[0, 2, 10, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨41291075057173930,[0, 2, 10, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨2810662444199946,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨20588478290402467,[0, 9, 2, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨3204504609514099,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t21667 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (0,1) (.branch (0,3) .done .done) .done) .done))
def c21728 : Cut := ⟨21728,[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f21728 : AnnotatedLeaf := [⟨⟨34787997099087413,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17303897589843493,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨731901016261438,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16409169253313648,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2824629079421942,[0, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t21728 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (0,1) .done .done)) .done))
def c21754 : Cut := ⟨21754,[(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,7074237752028440),(6799241983428195,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)]⟩
def f21754 : AnnotatedLeaf := [⟨⟨320958935042779,[0, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19929865015494507,[0, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10201014946972822,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24266119162998976,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17339635977418848,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t21754 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done))
def c21785 : Cut := ⟨21785,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(212227132560853208,219301370312881648),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,7785208384520970)]⟩
def f21785 : AnnotatedLeaf := [⟨⟨5379199699102221,[0, 6, 2, 7, 12, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨6078839089360998,[4, 0, 6, 2, 1, 9, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23434412998941574,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨4851035621260312,[11, 6, 2, 1, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32314106629262828,[4, 0, 6, 2, 1, 3]⟩,.terminal⟩]
def t21785 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (0,3) (.branch (0,0) .done .done) .done) .done) .done)
def c21787 : Cut := ⟨21787,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def f21787 : AnnotatedLeaf := [⟨⟨5379199699102221,[0, 6, 2, 7, 12, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨6078839089360998,[4, 0, 6, 2, 1, 9, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23434412998941574,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨4851035621260312,[11, 6, 2, 1, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32314106629262828,[4, 0, 6, 2, 1, 3]⟩,.terminal⟩]
def t21787 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (0,3) (.branch (0,0) .done .done) .done) .done) .done)
def c21788 : Cut := ⟨21788,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8610882487532388)]⟩
def f21788 : AnnotatedLeaf := [⟨⟨5379199699102221,[0, 6, 2, 7, 12, 1, 3, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6078839089360998,[4, 0, 6, 2, 1, 9, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23434412998941574,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨4851035621260312,[11, 6, 2, 1, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32314106629262828,[4, 0, 6, 2, 1, 3]⟩,.terminal⟩]
def t21788 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (0,3) (.branch (0,0) .done .done) .done) .done) .done)
def cuts : List Cut := [c21575,c21665,c21667,c21728,c21754,c21785,c21787,c21788]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21575,t21575,c21575.box),(f21665,t21665,c21665.box),(f21667,t21667,c21667.box),(f21728,t21728,c21728.box),(f21754,t21754,c21754.box),(f21785,t21785,c21785.box),(f21787,t21787,c21787.box),(f21788,t21788,c21788.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21575 : FifthStrict.CornerKernel.rawCheck f21575 t21575 c21575.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21575 : StrictCut c21575 := physical c21575 f21575 t21575 check21575
theorem check21665 : FifthStrict.CornerKernel.rawCheck f21665 t21665 c21665.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21665 : StrictCut c21665 := physical c21665 f21665 t21665 check21665
theorem check21667 : FifthStrict.CornerKernel.rawCheck f21667 t21667 c21667.box = true := check_of_batch batchCheckOK 2 rfl
theorem area21667 : StrictCut c21667 := physical c21667 f21667 t21667 check21667
theorem check21728 : FifthStrict.CornerKernel.rawCheck f21728 t21728 c21728.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21728 : StrictCut c21728 := physical c21728 f21728 t21728 check21728
theorem check21754 : FifthStrict.CornerKernel.rawCheck f21754 t21754 c21754.box = true := check_of_batch batchCheckOK 4 rfl
theorem area21754 : StrictCut c21754 := physical c21754 f21754 t21754 check21754
theorem check21785 : FifthStrict.CornerKernel.rawCheck f21785 t21785 c21785.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21785 : StrictCut c21785 := physical c21785 f21785 t21785 check21785
theorem check21787 : FifthStrict.CornerKernel.rawCheck f21787 t21787 c21787.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21787 : StrictCut c21787 := physical c21787 f21787 t21787 check21787
theorem check21788 : FifthStrict.CornerKernel.rawCheck f21788 t21788 c21788.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21788 : StrictCut c21788 := physical c21788 f21788 t21788 check21788
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21575
  · exact area21665
  · exact area21667
  · exact area21728
  · exact area21754
  · exact area21785
  · exact area21787
  · exact area21788
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0747
