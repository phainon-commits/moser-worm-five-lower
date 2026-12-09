import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0556
def c31498 : Cut := ⟨31498,[(61310060517579817,66026219018932111),(321877817717294032,325414936593308252),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(-7534522176590841,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0)]⟩
def f31498 : AnnotatedLeaf := [⟨⟨24291930865967827,[2, 7, 1, 5, 0]⟩,.terminal⟩,⟨⟨9262113730231673,[2, 7, 3, 5, 0]⟩,.terminal⟩,⟨⟨31721702485760167,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨6781846955968266,[2, 7, 1, 4, 5, 0, 6]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩]
def t31498 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c31504 : Cut := ⟨31504,[(61310060517579817,66026219018932111),(339563412097365133,382008838609535774),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]⟩
def f31504 : AnnotatedLeaf := [⟨⟨19925713365086283,[4, 9, 2, 1, 11, 8]⟩,(.rotate 2 .terminal)⟩,⟨⟨2879308687620930,[4, 9, 2, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24575181557968360,[4, 9, 2, 10, 1, 3]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24677390427252360,[2, 7, 1, 11, 4, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t31504 : CornerProof.Search := (.branch (2,3) (.branch (1,0) (.branch (2,0) .done .done) .done) .done)
def c31522 : Cut := ⟨31522,[(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-3886669168527551),(-5439393586742557,0),(-8610882487532389,0)]⟩
def f31522 : AnnotatedLeaf := [⟨⟨19234085914593395,[0, 2, 12, 1, 3, 5, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10359224466528324,[0, 2, 1, 3, 5, 10]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24883086179308217,[11, 2, 12, 1, 3, 4]⟩,.terminal⟩,⟨⟨17581197477497998,[0, 6, 7, 1, 3, 4, 10]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t31522 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (1,0) .done .done) .done))
def c31546 : Cut := ⟨31546,[(61310060517579817,63668139768255964),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-10763603109415486,-8610882487532389),(-10878787173485114,-2719696793371279),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f31546 : AnnotatedLeaf := [⟨⟨37534123248857517,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5668235174752118,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨1176780494568745,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27678455119749554,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t31546 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done (.branch (1,3) .done .done)) .done)
def c31547 : Cut := ⟨31547,[(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f31547 : AnnotatedLeaf := [⟨⟨16590179137925842,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨607659672301553,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14348935764008394,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨40510819463692145,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t31547 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done (.branch (0,1) .done .done)))
def c31575 : Cut := ⟨31575,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-17678029156913310,-16998104958570491),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f31575 : AnnotatedLeaf := [⟨⟨28954931763240603,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5270217632151437,[0, 6, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28933602931578159,[2, 1, 4, 9, 6]⟩,.terminal⟩,⟨⟨8898841710957735,[6, 2, 1, 3, 12, 0]⟩,.terminal⟩]
def t31575 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (2,0) .done .done)) .done)
def c31610 : Cut := ⟨31610,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-10763603109415486,-9687242798473938),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f31610 : AnnotatedLeaf := [⟨⟨34513301949342192,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨24515211337099918,[4, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7121300409590562,[0, 9, 6, 2, 1, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨5907780341895262,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩]
def t31610 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) .done (.branch (1,1) .done .done)))
def c31625 : Cut := ⟨31625,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-8879972565267777,-8610882487532389),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-2039772595028460),(-2690900777353873,-1614540466412324)]⟩
def f31625 : AnnotatedLeaf := [⟨⟨19664565888046755,[0, 9, 6, 2, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16673499405886172,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16069823942070179,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19649704801924828,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t31625 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)
def cuts : List Cut := [c31498,c31504,c31522,c31546,c31547,c31575,c31610,c31625]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31498,t31498,c31498.box),(f31504,t31504,c31504.box),(f31522,t31522,c31522.box),(f31546,t31546,c31546.box),(f31547,t31547,c31547.box),(f31575,t31575,c31575.box),(f31610,t31610,c31610.box),(f31625,t31625,c31625.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31498 : FifthStrict.CornerKernel.rawCheck f31498 t31498 c31498.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31498 : StrictCut c31498 := physical c31498 f31498 t31498 check31498
theorem check31504 : FifthStrict.CornerKernel.rawCheck f31504 t31504 c31504.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31504 : StrictCut c31504 := physical c31504 f31504 t31504 check31504
theorem check31522 : FifthStrict.CornerKernel.rawCheck f31522 t31522 c31522.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31522 : StrictCut c31522 := physical c31522 f31522 t31522 check31522
theorem check31546 : FifthStrict.CornerKernel.rawCheck f31546 t31546 c31546.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31546 : StrictCut c31546 := physical c31546 f31546 t31546 check31546
theorem check31547 : FifthStrict.CornerKernel.rawCheck f31547 t31547 c31547.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31547 : StrictCut c31547 := physical c31547 f31547 t31547 check31547
theorem check31575 : FifthStrict.CornerKernel.rawCheck f31575 t31575 c31575.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31575 : StrictCut c31575 := physical c31575 f31575 t31575 check31575
theorem check31610 : FifthStrict.CornerKernel.rawCheck f31610 t31610 c31610.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31610 : StrictCut c31610 := physical c31610 f31610 t31610 check31610
theorem check31625 : FifthStrict.CornerKernel.rawCheck f31625 t31625 c31625.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31625 : StrictCut c31625 := physical c31625 f31625 t31625 check31625
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31498
  · exact area31504
  · exact area31522
  · exact area31546
  · exact area31547
  · exact area31575
  · exact area31610
  · exact area31625
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0556
