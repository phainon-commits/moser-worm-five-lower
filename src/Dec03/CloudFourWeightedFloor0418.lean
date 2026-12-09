import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0418
def c4386 : Cut := ⟨4386,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15298294462713442,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f4386 : AnnotatedLeaf := [⟨⟨18990824756316540,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17599944791396384,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16127451746868912,[0, 9, 6, 2, 7, 1, 8, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19339372743346098,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t4386 : CornerProof.Search := .done
def c4393 : Cut := ⟨4393,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15298294462713442,-14958332363542032),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f4393 : AnnotatedLeaf := [⟨⟨18990824756316540,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17599944791396384,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16127451746868912,[0, 9, 6, 2, 7, 1, 8, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19339372743346098,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t4393 : CornerProof.Search := .done
def c4397 : Cut := ⟨4397,[(70742377520284405,71921417145622478),(348406209287400683,350174768725407793),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4397 : AnnotatedLeaf := [⟨⟨12115778981516172,[4, 0, 9, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16753374239991024,[4, 0, 2, 7, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨20523456667553322,[4, 0, 9, 6, 2, 7, 1, 3]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22664984148867416,[0, 9, 6, 2, 7, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t4397 : CornerProof.Search := .done
def c4398 : Cut := ⟨4398,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f4398 : AnnotatedLeaf := [⟨⟨48462528584616272,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2052292509868263,[0, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨11086864345879465,[0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10455908597563934,[0, 6, 2, 7, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t4398 : CornerProof.Search := .done
def c4400 : Cut := ⟨4400,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f4400 : AnnotatedLeaf := [⟨⟨12381487048191168,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨30026517898289169,[0, 9, 6, 2, 7, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨20308236435298583,[0, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9341352656149015,[0, 9, 2, 7, 10, 1, 8, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t4400 : CornerProof.Search := .done
def c4411 : Cut := ⟨4411,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]⟩
def f4411 : AnnotatedLeaf := [⟨⟨777900566682618,[0, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13845184669260283,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨40563838184859379,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16870670617125654,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t4411 : CornerProof.Search := .done
def c4416 : Cut := ⟨4416,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f4416 : AnnotatedLeaf := [⟨⟨38593068065418159,[0, 6, 2, 7, 1, 11, 8, 5, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11883515234482824,[0, 6, 2, 7, 10, 1, 3, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19886418177443162,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1694592560583790,[0, 6, 2, 7, 10, 1, 11, 8, 3, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t4416 : CornerProof.Search := .done
def c4433 : Cut := ⟨4433,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4433 : AnnotatedLeaf := [⟨⟨21148497157071099,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14013560928672769,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14018687394143004,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22876848558041063,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4433 : CornerProof.Search := .done
def c4434 : Cut := ⟨4434,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4434 : AnnotatedLeaf := [⟨⟨21148497157071099,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨14013560928672769,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨14018687394143004,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨22876848558041063,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4434 : CornerProof.Search := .done
def c4440 : Cut := ⟨4440,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-277188991017280)]⟩
def f4440 : AnnotatedLeaf := [⟨⟨15494435927239022,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨816177128290001,[2, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25735902360381090,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨30011078622017820,[2, 7, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t4440 : CornerProof.Search := .done
def c4443 : Cut := ⟨4443,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-221169255684373)]⟩
def f4443 : AnnotatedLeaf := [⟨⟨15494435927239022,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨816177128290001,[2, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25735902360381090,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨30011078622017820,[2, 7, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t4443 : CornerProof.Search := .done
def c4444 : Cut := ⟨4444,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,-279972575874965)]⟩
def f4444 : AnnotatedLeaf := [⟨⟨15494435927239022,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨816177128290001,[2, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25735902360381090,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨30011078622017820,[2, 7, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t4444 : CornerProof.Search := .done
def c4445 : Cut := ⟨4445,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-220065333343712)]⟩
def f4445 : AnnotatedLeaf := [⟨⟨15494435927239022,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨816177128290001,[2, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25735902360381090,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨30011078622017820,[2, 7, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t4445 : CornerProof.Search := .done
def c4447 : Cut := ⟨4447,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,-279908444616271)]⟩
def f4447 : AnnotatedLeaf := [⟨⟨15494435927239022,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨816177128290001,[2, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25735902360381090,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨30011078622017820,[2, 7, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t4447 : CornerProof.Search := .done
def c4448 : Cut := ⟨4448,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-604445760099933)]⟩
def f4448 : AnnotatedLeaf := [⟨⟨15494435927239022,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨816177128290001,[2, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25735902360381090,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨30011078622017820,[2, 7, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t4448 : CornerProof.Search := .done
def c4449 : Cut := ⟨4449,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,-572089018073142)]⟩
def f4449 : AnnotatedLeaf := [⟨⟨15494435927239022,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨816177128290001,[2, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25735902360381090,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨30011078622017820,[2, 7, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t4449 : CornerProof.Search := .done
def c4451 : Cut := ⟨4451,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-206996968088994)]⟩
def f4451 : AnnotatedLeaf := [⟨⟨15494435927239022,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨816177128290001,[2, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25735902360381090,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨30011078622017820,[2, 7, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t4451 : CornerProof.Search := .done
def c4456 : Cut := ⟨4456,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f4456 : AnnotatedLeaf := [⟨⟨3370359137995275,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22852413660935199,[0, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨42191703931715056,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3643117307282404,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12, 4]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t4456 : CornerProof.Search := .done
def cuts : List Cut := [c4386,c4393,c4397,c4398,c4400,c4411,c4416,c4433,c4434,c4440,c4443,c4444,c4445,c4447,c4448,c4449,c4451,c4456]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4386,t4386,c4386.box),(f4393,t4393,c4393.box),(f4397,t4397,c4397.box),(f4398,t4398,c4398.box),(f4400,t4400,c4400.box),(f4411,t4411,c4411.box),(f4416,t4416,c4416.box),(f4433,t4433,c4433.box),(f4434,t4434,c4434.box),(f4440,t4440,c4440.box),(f4443,t4443,c4443.box),(f4444,t4444,c4444.box),(f4445,t4445,c4445.box),(f4447,t4447,c4447.box),(f4448,t4448,c4448.box),(f4449,t4449,c4449.box),(f4451,t4451,c4451.box),(f4456,t4456,c4456.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4386 : FifthStrict.CornerKernel.rawCheck f4386 t4386 c4386.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4386 : StrictCut c4386 := physical c4386 f4386 t4386 check4386
theorem check4393 : FifthStrict.CornerKernel.rawCheck f4393 t4393 c4393.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4393 : StrictCut c4393 := physical c4393 f4393 t4393 check4393
theorem check4397 : FifthStrict.CornerKernel.rawCheck f4397 t4397 c4397.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4397 : StrictCut c4397 := physical c4397 f4397 t4397 check4397
theorem check4398 : FifthStrict.CornerKernel.rawCheck f4398 t4398 c4398.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4398 : StrictCut c4398 := physical c4398 f4398 t4398 check4398
theorem check4400 : FifthStrict.CornerKernel.rawCheck f4400 t4400 c4400.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4400 : StrictCut c4400 := physical c4400 f4400 t4400 check4400
theorem check4411 : FifthStrict.CornerKernel.rawCheck f4411 t4411 c4411.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4411 : StrictCut c4411 := physical c4411 f4411 t4411 check4411
theorem check4416 : FifthStrict.CornerKernel.rawCheck f4416 t4416 c4416.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4416 : StrictCut c4416 := physical c4416 f4416 t4416 check4416
theorem check4433 : FifthStrict.CornerKernel.rawCheck f4433 t4433 c4433.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4433 : StrictCut c4433 := physical c4433 f4433 t4433 check4433
theorem check4434 : FifthStrict.CornerKernel.rawCheck f4434 t4434 c4434.box = true := check_of_batch batchCheckOK 8 rfl
theorem area4434 : StrictCut c4434 := physical c4434 f4434 t4434 check4434
theorem check4440 : FifthStrict.CornerKernel.rawCheck f4440 t4440 c4440.box = true := check_of_batch batchCheckOK 9 rfl
theorem area4440 : StrictCut c4440 := physical c4440 f4440 t4440 check4440
theorem check4443 : FifthStrict.CornerKernel.rawCheck f4443 t4443 c4443.box = true := check_of_batch batchCheckOK 10 rfl
theorem area4443 : StrictCut c4443 := physical c4443 f4443 t4443 check4443
theorem check4444 : FifthStrict.CornerKernel.rawCheck f4444 t4444 c4444.box = true := check_of_batch batchCheckOK 11 rfl
theorem area4444 : StrictCut c4444 := physical c4444 f4444 t4444 check4444
theorem check4445 : FifthStrict.CornerKernel.rawCheck f4445 t4445 c4445.box = true := check_of_batch batchCheckOK 12 rfl
theorem area4445 : StrictCut c4445 := physical c4445 f4445 t4445 check4445
theorem check4447 : FifthStrict.CornerKernel.rawCheck f4447 t4447 c4447.box = true := check_of_batch batchCheckOK 13 rfl
theorem area4447 : StrictCut c4447 := physical c4447 f4447 t4447 check4447
theorem check4448 : FifthStrict.CornerKernel.rawCheck f4448 t4448 c4448.box = true := check_of_batch batchCheckOK 14 rfl
theorem area4448 : StrictCut c4448 := physical c4448 f4448 t4448 check4448
theorem check4449 : FifthStrict.CornerKernel.rawCheck f4449 t4449 c4449.box = true := check_of_batch batchCheckOK 15 rfl
theorem area4449 : StrictCut c4449 := physical c4449 f4449 t4449 check4449
theorem check4451 : FifthStrict.CornerKernel.rawCheck f4451 t4451 c4451.box = true := check_of_batch batchCheckOK 16 rfl
theorem area4451 : StrictCut c4451 := physical c4451 f4451 t4451 check4451
theorem check4456 : FifthStrict.CornerKernel.rawCheck f4456 t4456 c4456.box = true := check_of_batch batchCheckOK 17 rfl
theorem area4456 : StrictCut c4456 := physical c4456 f4456 t4456 check4456
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4386
  · exact area4393
  · exact area4397
  · exact area4398
  · exact area4400
  · exact area4411
  · exact area4416
  · exact area4433
  · exact area4434
  · exact area4440
  · exact area4443
  · exact area4444
  · exact area4445
  · exact area4447
  · exact area4448
  · exact area4449
  · exact area4451
  · exact area4456
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0418
