import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0526
def c12780 : Cut := ⟨12780,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-16998104958570491,-16318180760227671),(-9552697759606245,-9418152720738551),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]⟩
def f12780 : AnnotatedLeaf := [⟨⟨28354543061857787,[4, 0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨7201837381006903,[4, 0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨9613860497627215,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.rotate 3 .terminal)⟩,⟨⟨26887353097436029,[9, 6, 2, 7, 1, 11, 4, 0]⟩,(.rotate 1 .terminal)⟩]
def t12780 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) .done (.branch (2,3) .done .done)))
def c12826 : Cut := ⟨12826,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f12826 : AnnotatedLeaf := [⟨⟨18399840560771165,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3443451626569134,[0, 6, 2, 7, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨36249550646445930,[0, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13964751204141704,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,.terminal⟩]
def t12826 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (2,0) .done .done)))
def c12830 : Cut := ⟨12830,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f12830 : AnnotatedLeaf := [⟨⟨26997574699119453,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨4083112797566532,[2, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6152101414313646,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨34824805126928303,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t12830 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (2,0) .done .done)))
def c12867 : Cut := ⟨12867,[(70742377520284405,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f12867 : AnnotatedLeaf := [⟨⟨6494125378488056,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨19194778785276082,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨16125088241657016,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30243601632506780,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t12867 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)
def c12890 : Cut := ⟨12890,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f12890 : AnnotatedLeaf := [⟨⟨14001521545860912,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24946135349112306,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14286518841883330,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18823418301071386,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.rotate 4 .terminal)⟩]
def t12890 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,1) .done .done) .done))
def c12903 : Cut := ⟨12903,[(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,14148475504056880),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-4305441243766195,-1076360310941549)]⟩
def f12903 : AnnotatedLeaf := [⟨⟨36116043056788398,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨6678843939940374,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15720171328542392,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13542535712656770,[0, 6, 2, 7, 10, 1, 11, 3, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t12903 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (1,0) .done .done)) .done)
def c13053 : Cut := ⟨13053,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f13053 : AnnotatedLeaf := [⟨⟨45527168865071557,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨8246212839164490,[6, 2, 7, 10, 1, 3, 12, 0]⟩,.terminal⟩,⟨⟨18190358686551773,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨93853647140114,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩]
def t13053 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (0,3) .done .done) .done) .done)
def c13067 : Cut := ⟨13067,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f13067 : AnnotatedLeaf := [⟨⟨12998813391455757,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3941714973419440,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨12959676462175561,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨42157389210877176,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t13067 : CornerProof.Search := (.branch (2,0) (.branch (2,1) (.branch (1,0) .done .done) .done) .done)
def cuts : List Cut := [c12780,c12826,c12830,c12867,c12890,c12903,c13053,c13067]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12780,t12780,c12780.box),(f12826,t12826,c12826.box),(f12830,t12830,c12830.box),(f12867,t12867,c12867.box),(f12890,t12890,c12890.box),(f12903,t12903,c12903.box),(f13053,t13053,c13053.box),(f13067,t13067,c13067.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12780 : FifthStrict.CornerKernel.rawCheck f12780 t12780 c12780.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12780 : StrictCut c12780 := physical c12780 f12780 t12780 check12780
theorem check12826 : FifthStrict.CornerKernel.rawCheck f12826 t12826 c12826.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12826 : StrictCut c12826 := physical c12826 f12826 t12826 check12826
theorem check12830 : FifthStrict.CornerKernel.rawCheck f12830 t12830 c12830.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12830 : StrictCut c12830 := physical c12830 f12830 t12830 check12830
theorem check12867 : FifthStrict.CornerKernel.rawCheck f12867 t12867 c12867.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12867 : StrictCut c12867 := physical c12867 f12867 t12867 check12867
theorem check12890 : FifthStrict.CornerKernel.rawCheck f12890 t12890 c12890.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12890 : StrictCut c12890 := physical c12890 f12890 t12890 check12890
theorem check12903 : FifthStrict.CornerKernel.rawCheck f12903 t12903 c12903.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12903 : StrictCut c12903 := physical c12903 f12903 t12903 check12903
theorem check13053 : FifthStrict.CornerKernel.rawCheck f13053 t13053 c13053.box = true := check_of_batch batchCheckOK 6 rfl
theorem area13053 : StrictCut c13053 := physical c13053 f13053 t13053 check13053
theorem check13067 : FifthStrict.CornerKernel.rawCheck f13067 t13067 c13067.box = true := check_of_batch batchCheckOK 7 rfl
theorem area13067 : StrictCut c13067 := physical c13067 f13067 t13067 check13067
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12780
  · exact area12826
  · exact area12830
  · exact area12867
  · exact area12890
  · exact area12903
  · exact area13053
  · exact area13067
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0526
