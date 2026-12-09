import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0203
def c18345 : Cut := ⟨18345,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f18345 : AnnotatedLeaf := [⟨⟨3656946608030227,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3948566357524321,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨12472777186838566,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5915629581529443,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24354443591338747,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨21709230712666629,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18345 : CornerProof.Search := (.branch (1,3) .done .done)
def c18442 : Cut := ⟨18442,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f18442 : AnnotatedLeaf := [⟨⟨32405119766045968,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨6860774593079364,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6962148026618089,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3918968985055052,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4429052443458557,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17481530223670903,[0, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t18442 : CornerProof.Search := (.branch (1,1) .done .done)
def c18548 : Cut := ⟨18548,[(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(11558711371827932,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,4079545190056917),(-2152720621883098,0)]⟩
def f18548 : AnnotatedLeaf := [⟨⟨17727506026678774,[0, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5834966359292718,[0, 9, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7883119162435795,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13798313870469591,[0, 9, 2, 7, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12665092479727149,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14148596139323906,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t18548 : CornerProof.Search := (.branch (0,3) .done .done)
def c18642 : Cut := ⟨18642,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,14148475504056880),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f18642 : AnnotatedLeaf := [⟨⟨9524257023556240,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨416564951133261,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨25216821214325257,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨15276099615864250,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13272729022148676,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8351122210900250,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t18642 : CornerProof.Search := (.branch (1,0) .done .done)
def c18700 : Cut := ⟨18700,[(71921417145622478,73100456770960552),(343984810692382908,344869090411386463),(0,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-11898673470999344,-11558711371827934),(-9687242798473938,-8610882487532389),(-4079545190056918,0),(-3229080932824647,0)]⟩
def f18700 : AnnotatedLeaf := [⟨⟨14597402915218871,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5009993886084441,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4165138915386400,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10432263927774877,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8873115357319459,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨28979679036143886,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t18700 : CornerProof.Search := (.branch (0,3) .done .done)
def c18743 : Cut := ⟨18743,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10198862975142295,-9518938776799475),(-6458161865649292,-4305441243766195),(-12238635570170754,-11558711371827934),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f18743 : AnnotatedLeaf := [⟨⟨17287501172550539,[0, 6, 2, 10, 1, 11, 3, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨818012723440523,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1111328996637026,[0, 9, 6, 2, 1, 11, 5, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5057053470761519,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨37523004690039870,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10260692984498455,[0, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t18743 : CornerProof.Search := (.branch (2,0) .done .done)
def c19123 : Cut := ⟨19123,[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(0,2719696793371278),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f19123 : AnnotatedLeaf := [⟨⟨14257595269666881,[9, 8, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4476979313870490,[9, 8, 1, 11, 4, 7, 12]⟩,.terminal⟩,⟨⟨14685151885767131,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13901399522656445,[0, 8, 2, 3, 10, 1, 11, 4, 7]⟩,(.cut 0 6 true (.side 8 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨5910385794470100,[9, 2, 3, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨18826082251496886,[9, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t19123 : CornerProof.Search := (.branch (0,0) .done .done)
def c19124 : Cut := ⟨19124,[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(0,2719696793371278),(6458161865649291,8610882487532388),(-5439393586742557,-4079545190056918),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f19124 : AnnotatedLeaf := [⟨⟨14257595269666881,[9, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4476979313870490,[9, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14685151885767131,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13901399522656445,[0, 8, 2, 3, 10, 1, 11, 4, 7]⟩,(.cut 2 8 true (.side 3 true) (.cut 0 4 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨5910385794470100,[9, 2, 3, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨18826082251496886,[9, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t19124 : CornerProof.Search := (.branch (0,0) .done .done)
def cuts : List Cut := [c18345,c18442,c18548,c18642,c18700,c18743,c19123,c19124]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18345,t18345,c18345.box),(f18442,t18442,c18442.box),(f18548,t18548,c18548.box),(f18642,t18642,c18642.box),(f18700,t18700,c18700.box),(f18743,t18743,c18743.box),(f19123,t19123,c19123.box),(f19124,t19124,c19124.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18345 : FifthStrict.CornerKernel.rawCheck f18345 t18345 c18345.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18345 : StrictCut c18345 := physical c18345 f18345 t18345 check18345
theorem check18442 : FifthStrict.CornerKernel.rawCheck f18442 t18442 c18442.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18442 : StrictCut c18442 := physical c18442 f18442 t18442 check18442
theorem check18548 : FifthStrict.CornerKernel.rawCheck f18548 t18548 c18548.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18548 : StrictCut c18548 := physical c18548 f18548 t18548 check18548
theorem check18642 : FifthStrict.CornerKernel.rawCheck f18642 t18642 c18642.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18642 : StrictCut c18642 := physical c18642 f18642 t18642 check18642
theorem check18700 : FifthStrict.CornerKernel.rawCheck f18700 t18700 c18700.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18700 : StrictCut c18700 := physical c18700 f18700 t18700 check18700
theorem check18743 : FifthStrict.CornerKernel.rawCheck f18743 t18743 c18743.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18743 : StrictCut c18743 := physical c18743 f18743 t18743 check18743
theorem check19123 : FifthStrict.CornerKernel.rawCheck f19123 t19123 c19123.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19123 : StrictCut c19123 := physical c19123 f19123 t19123 check19123
theorem check19124 : FifthStrict.CornerKernel.rawCheck f19124 t19124 c19124.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19124 : StrictCut c19124 := physical c19124 f19124 t19124 check19124
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18345
  · exact area18442
  · exact area18548
  · exact area18642
  · exact area18700
  · exact area18743
  · exact area19123
  · exact area19124
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0203
