import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0611
def c6394 : Cut := ⟨6394,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9779733764453200),(-5439393586742557,-2719696793371279),(-2152720621883098,-981918745891678)]⟩
def f6394 : AnnotatedLeaf := [⟨⟨8884475372261611,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6127791055582694,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7931863458671474,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨26752864155405294,[0, 9, 6, 2, 1, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨22360599996006860,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩]
def t6394 : CornerProof.Search := .done
def c6399 : Cut := ⟨6399,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8718308110451952),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f6399 : AnnotatedLeaf := [⟨⟨3715663239278245,[6, 2, 10, 1, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5240447109232261,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨16224592573263991,[6, 2, 7, 1, 11, 5, 0, 9]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2860528172771637,[0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨44016362943381800,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t6399 : CornerProof.Search := .done
def c6402 : Cut := ⟨6402,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6402 : AnnotatedLeaf := [⟨⟨7204000045576763,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4935901020292918,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨201164698485158,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24805254249972060,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨34911274023601035,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t6402 : CornerProof.Search := .done
def c6403 : Cut := ⟨6403,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6403 : AnnotatedLeaf := [⟨⟨7204000045576763,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4935901020292918,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨201164698485158,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨24805254249972060,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨34911274023601035,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t6403 : CornerProof.Search := .done
def c6404 : Cut := ⟨6404,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f6404 : AnnotatedLeaf := [⟨⟨386265236857205,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22094262496269459,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1277391485427562,[0, 6, 2, 7, 10, 1, 3, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨44319431591151152,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3980243228222555,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t6404 : CornerProof.Search := .done
def c6407 : Cut := ⟨6407,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6407 : AnnotatedLeaf := [⟨⟨386265236857205,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22094262496269459,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1277391485427562,[0, 6, 2, 7, 10, 1, 3, 12]⟩,.terminal⟩,⟨⟨44319431591151152,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨3980243228222555,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t6407 : CornerProof.Search := .done
def c6453 : Cut := ⟨6453,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f6453 : AnnotatedLeaf := [⟨⟨20780441285406135,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5068435106786563,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34424813387998952,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11593430024093067,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨190474233643216,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 4 .terminal)⟩]
def t6453 : CornerProof.Search := .done
def c6460 : Cut := ⟨6460,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-294509474896176)]⟩
def f6460 : AnnotatedLeaf := [⟨⟨11787703373838353,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5602912665516640,[2, 7, 1, 4, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13171900141019996,[2, 7, 1, 3, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4628109317831027,[6, 2, 7, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨36866968539721917,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t6460 : CornerProof.Search := .done
def c6462 : Cut := ⟨6462,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f6462 : AnnotatedLeaf := [⟨⟨20780441285406135,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5068435106786563,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34424813387998952,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11593430024093067,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨190474233643216,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6462 : CornerProof.Search := .done
def c6470 : Cut := ⟨6470,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f6470 : AnnotatedLeaf := [⟨⟨4111150475353133,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27269571120583195,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10479267291627068,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15808765476084912,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14388839674279626,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t6470 : CornerProof.Search := .done
def c6477 : Cut := ⟨6477,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6477 : AnnotatedLeaf := [⟨⟨14777614043393931,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12546426664771203,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1294163756408410,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12206927382519099,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31232462190835291,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t6477 : CornerProof.Search := .done
def c6487 : Cut := ⟨6487,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f6487 : AnnotatedLeaf := [⟨⟨20780441285406135,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨5068435106786563,[0, 9, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨34424813387998952,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨11593430024093067,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨190474233643216,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6487 : CornerProof.Search := .done
def c6488 : Cut := ⟨6488,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6488 : AnnotatedLeaf := [⟨⟨20780441285406135,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5068435106786563,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34424813387998952,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11593430024093067,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨190474233643216,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6488 : CornerProof.Search := .done
def c6496 : Cut := ⟨6496,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6496 : AnnotatedLeaf := [⟨⟨15276861624921201,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨872177840418081,[2, 1, 11, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12714135670862897,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨36541416039986480,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6653002861739274,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t6496 : CornerProof.Search := .done
def c6516 : Cut := ⟨6516,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6516 : AnnotatedLeaf := [⟨⟨17035398456436811,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3279775684015743,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5261965380309432,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10651051813659221,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨35829402703506727,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6516 : CornerProof.Search := .done
def c6527 : Cut := ⟨6527,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6527 : AnnotatedLeaf := [⟨⟨17035398456436811,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3279775684015743,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5261965380309432,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10651051813659221,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35829402703506727,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6527 : CornerProof.Search := .done
def c6535 : Cut := ⟨6535,[(0,2358079250676146),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(7534522176590839,8610882487532388),(-12238635570170754,-10878787173485114),(9418152720738549,9687242798473936),(-5439393586742557,-2719696793371279),(558047154722971,2152720621883097)]⟩
def f6535 : AnnotatedLeaf := [⟨⟨42482779501676,[9, 5, 10, 1, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨6758608447190020,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23831471863479702,[9, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨30681357322270952,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10743673625485583,[9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t6535 : CornerProof.Search := .done
def c6554 : Cut := ⟨6554,[(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6554 : AnnotatedLeaf := [⟨⟨13562744120789519,[7, 0, 9, 8, 5, 10, 1, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2992297228857817,[7, 0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨24085525851013855,[7, 0, 9, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14442639257471469,[9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨16974387579795274,[9, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t6554 : CornerProof.Search := .done
def cuts : List Cut := [c6394,c6399,c6402,c6403,c6404,c6407,c6453,c6460,c6462,c6470,c6477,c6487,c6488,c6496,c6516,c6527,c6535,c6554]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6394,t6394,c6394.box),(f6399,t6399,c6399.box),(f6402,t6402,c6402.box),(f6403,t6403,c6403.box),(f6404,t6404,c6404.box),(f6407,t6407,c6407.box),(f6453,t6453,c6453.box),(f6460,t6460,c6460.box),(f6462,t6462,c6462.box),(f6470,t6470,c6470.box),(f6477,t6477,c6477.box),(f6487,t6487,c6487.box),(f6488,t6488,c6488.box),(f6496,t6496,c6496.box),(f6516,t6516,c6516.box),(f6527,t6527,c6527.box),(f6535,t6535,c6535.box),(f6554,t6554,c6554.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6394 : FifthStrict.CornerKernel.rawCheck f6394 t6394 c6394.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6394 : StrictCut c6394 := physical c6394 f6394 t6394 check6394
theorem check6399 : FifthStrict.CornerKernel.rawCheck f6399 t6399 c6399.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6399 : StrictCut c6399 := physical c6399 f6399 t6399 check6399
theorem check6402 : FifthStrict.CornerKernel.rawCheck f6402 t6402 c6402.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6402 : StrictCut c6402 := physical c6402 f6402 t6402 check6402
theorem check6403 : FifthStrict.CornerKernel.rawCheck f6403 t6403 c6403.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6403 : StrictCut c6403 := physical c6403 f6403 t6403 check6403
theorem check6404 : FifthStrict.CornerKernel.rawCheck f6404 t6404 c6404.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6404 : StrictCut c6404 := physical c6404 f6404 t6404 check6404
theorem check6407 : FifthStrict.CornerKernel.rawCheck f6407 t6407 c6407.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6407 : StrictCut c6407 := physical c6407 f6407 t6407 check6407
theorem check6453 : FifthStrict.CornerKernel.rawCheck f6453 t6453 c6453.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6453 : StrictCut c6453 := physical c6453 f6453 t6453 check6453
theorem check6460 : FifthStrict.CornerKernel.rawCheck f6460 t6460 c6460.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6460 : StrictCut c6460 := physical c6460 f6460 t6460 check6460
theorem check6462 : FifthStrict.CornerKernel.rawCheck f6462 t6462 c6462.box = true := check_of_batch batchCheckOK 8 rfl
theorem area6462 : StrictCut c6462 := physical c6462 f6462 t6462 check6462
theorem check6470 : FifthStrict.CornerKernel.rawCheck f6470 t6470 c6470.box = true := check_of_batch batchCheckOK 9 rfl
theorem area6470 : StrictCut c6470 := physical c6470 f6470 t6470 check6470
theorem check6477 : FifthStrict.CornerKernel.rawCheck f6477 t6477 c6477.box = true := check_of_batch batchCheckOK 10 rfl
theorem area6477 : StrictCut c6477 := physical c6477 f6477 t6477 check6477
theorem check6487 : FifthStrict.CornerKernel.rawCheck f6487 t6487 c6487.box = true := check_of_batch batchCheckOK 11 rfl
theorem area6487 : StrictCut c6487 := physical c6487 f6487 t6487 check6487
theorem check6488 : FifthStrict.CornerKernel.rawCheck f6488 t6488 c6488.box = true := check_of_batch batchCheckOK 12 rfl
theorem area6488 : StrictCut c6488 := physical c6488 f6488 t6488 check6488
theorem check6496 : FifthStrict.CornerKernel.rawCheck f6496 t6496 c6496.box = true := check_of_batch batchCheckOK 13 rfl
theorem area6496 : StrictCut c6496 := physical c6496 f6496 t6496 check6496
theorem check6516 : FifthStrict.CornerKernel.rawCheck f6516 t6516 c6516.box = true := check_of_batch batchCheckOK 14 rfl
theorem area6516 : StrictCut c6516 := physical c6516 f6516 t6516 check6516
theorem check6527 : FifthStrict.CornerKernel.rawCheck f6527 t6527 c6527.box = true := check_of_batch batchCheckOK 15 rfl
theorem area6527 : StrictCut c6527 := physical c6527 f6527 t6527 check6527
theorem check6535 : FifthStrict.CornerKernel.rawCheck f6535 t6535 c6535.box = true := check_of_batch batchCheckOK 16 rfl
theorem area6535 : StrictCut c6535 := physical c6535 f6535 t6535 check6535
theorem check6554 : FifthStrict.CornerKernel.rawCheck f6554 t6554 c6554.box = true := check_of_batch batchCheckOK 17 rfl
theorem area6554 : StrictCut c6554 := physical c6554 f6554 t6554 check6554
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6394
  · exact area6399
  · exact area6402
  · exact area6403
  · exact area6404
  · exact area6407
  · exact area6453
  · exact area6460
  · exact area6462
  · exact area6470
  · exact area6477
  · exact area6487
  · exact area6488
  · exact area6496
  · exact area6516
  · exact area6527
  · exact area6535
  · exact area6554
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0611
