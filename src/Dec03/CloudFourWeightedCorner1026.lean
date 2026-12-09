import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1026
def c16505 : Cut := ⟨16505,[(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(679924198342819,1359848396685639),(-4305441243766195,0)]⟩
def f16505 : AnnotatedLeaf := [⟨⟨10969490246441107,[0, 2, 1, 3, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24102184125603543,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3142793188943325,[0, 9, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8967080973087593,[0, 9, 7, 8, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9811524349963635,[0, 7, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15064521153888730,[0, 9, 8, 1, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t16505 : CornerProof.Search := (.branch (0,3) (.branch (2,0) .done (.branch (2,3) .done (.branch (1,0) .done .done))) (.branch (2,0) .done (.branch (1,0) (.branch (1,3) .done (.branch (2,3) .done .done)) .done)))
def c16836 : Cut := ⟨16836,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,14148475504056880),(-5439393586742557,-4079545190056918),(-9687242798473938,-8610882487532389),(-9518938776799475,-8159090380113836),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-1076360310941549)]⟩
def f16836 : AnnotatedLeaf := [⟨⟨14315283642647235,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8792226943351653,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2066019769749137,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23953739765381743,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15888898924894507,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7041424991903658,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t16836 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done (.branch (0,3) (.branch (0,1) .done (.branch (2,2) (.branch (1,1) .done .done) .done)) (.branch (0,1) .done .done))) .done))
def c16842 : Cut := ⟨16842,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f16842 : AnnotatedLeaf := [⟨⟨4808629727168992,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25008071589376478,[2, 7, 10, 1, 8, 4, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨13490720898223947,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1881734492675789,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11988453297024526,[4, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14879984033458200,[0, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t16842 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (1,0) .done (.branch (1,3) (.branch (0,0) .done (.branch (0,1) .done (.branch (2,1) (.branch (0,3) .done .done) .done))) .done)) .done) .done)
def c19360 : Cut := ⟨19360,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,1076360310941548)]⟩
def f19360 : AnnotatedLeaf := [⟨⟨9430715467286619,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19902687885217310,[0, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨6088819072224070,[2, 1, 11, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3219413328939960,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5791317117207590,[2, 7, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27624641167052384,[2, 10, 1, 11, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩]
def t19360 : CornerProof.Search := (.branch (0,3) (.branch (0,1) (.branch (2,3) (.branch (1,1) (.branch (2,0) .done (.branch (1,0) (.branch (0,0) (.branch (2,1) .done .done) .done) .done)) .done) .done) .done) .done)
def c19652 : Cut := ⟨19652,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f19652 : AnnotatedLeaf := [⟨⟨3029665645577874,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14523607623179708,[4, 0, 9, 6, 2, 7, 1, 3]⟩,(.rotate 6 .terminal)⟩,⟨⟨26767024742903415,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1879725741247068,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5950807726784352,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19906762558235516,[4, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 3 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t19652 : CornerProof.Search := (.branch (1,0) (.branch (0,1) (.branch (1,1) .done (.branch (0,0) .done .done)) .done) (.branch (0,1) (.branch (2,3) (.branch (1,1) .done (.branch (1,3) .done .done)) .done) .done))
def c20287 : Cut := ⟨20287,[(66026219018932111,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f20287 : AnnotatedLeaf := [⟨⟨8767494840315024,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2755354133492976,[0, 8, 10, 11, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨30106752083695363,[0, 9, 7, 8, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9830320429253240,[0, 9, 2, 10, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18833037629587479,[0, 9, 7, 8, 10, 11, 6, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1764634921583851,[0, 9, 8, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t20287 : CornerProof.Search := (.branch (0,1) .done (.branch (1,0) .done (.branch (2,1) (.branch (2,3) (.branch (1,3) .done .done) (.branch (2,0) (.branch (2,2) (.branch (1,3) .done .done) .done) .done)) .done)))
def c20617 : Cut := ⟨20617,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,14148475504056880),(-19037877553598949,-18357953355256130),(-7534522176590841,-6996342021120067),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f20617 : AnnotatedLeaf := [⟨⟨17995695222377804,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨20362751731820413,[4, 0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8350298223962128,[4, 0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨7230603918237744,[4, 0, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13472474244616407,[4, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4645770696913437,[4, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t20617 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (1,0) .done (.branch (1,3) .done (.branch (2,2) (.branch (0,1) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done)))) .done)
def c21652 : Cut := ⟨21652,[(0,18864634005409174),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(0,10878787173485113),(0,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f21652 : AnnotatedLeaf := [⟨⟨11279749637896530,[0, 9, 7, 3, 1, 5, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨8910051350574245,[0, 9, 7, 10, 1, 5, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8087150744357347,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13393522914029345,[0, 9, 7, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6669414050839007,[0, 7, 10, 1, 11, 5, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23717705340231460,[0, 9, 7, 1, 11, 5, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t21652 : CornerProof.Search := (.branch (1,3) (.branch (1,0) (.branch (0,0) (.branch (0,1) .done .done) .done) (.branch (0,0) (.branch (2,0) .done .done) (.branch (2,1) .done (.branch (2,0) .done .done)))) .done)
def cuts : List Cut := [c16505,c16836,c16842,c19360,c19652,c20287,c20617,c21652]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16505,t16505,c16505.box),(f16836,t16836,c16836.box),(f16842,t16842,c16842.box),(f19360,t19360,c19360.box),(f19652,t19652,c19652.box),(f20287,t20287,c20287.box),(f20617,t20617,c20617.box),(f21652,t21652,c21652.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16505 : FifthStrict.CornerKernel.rawCheck f16505 t16505 c16505.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16505 : StrictCut c16505 := physical c16505 f16505 t16505 check16505
theorem check16836 : FifthStrict.CornerKernel.rawCheck f16836 t16836 c16836.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16836 : StrictCut c16836 := physical c16836 f16836 t16836 check16836
theorem check16842 : FifthStrict.CornerKernel.rawCheck f16842 t16842 c16842.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16842 : StrictCut c16842 := physical c16842 f16842 t16842 check16842
theorem check19360 : FifthStrict.CornerKernel.rawCheck f19360 t19360 c19360.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19360 : StrictCut c19360 := physical c19360 f19360 t19360 check19360
theorem check19652 : FifthStrict.CornerKernel.rawCheck f19652 t19652 c19652.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19652 : StrictCut c19652 := physical c19652 f19652 t19652 check19652
theorem check20287 : FifthStrict.CornerKernel.rawCheck f20287 t20287 c20287.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20287 : StrictCut c20287 := physical c20287 f20287 t20287 check20287
theorem check20617 : FifthStrict.CornerKernel.rawCheck f20617 t20617 c20617.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20617 : StrictCut c20617 := physical c20617 f20617 t20617 check20617
theorem check21652 : FifthStrict.CornerKernel.rawCheck f21652 t21652 c21652.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21652 : StrictCut c21652 := physical c21652 f21652 t21652 check21652
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16505
  · exact area16836
  · exact area16842
  · exact area19360
  · exact area19652
  · exact area20287
  · exact area20617
  · exact area21652
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1026
