import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0575
def c32767 : Cut := ⟨32767,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-12238635570170754,-10878787173485114),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-269090077735388,0)]⟩
def f32767 : AnnotatedLeaf := [⟨⟨1910762173858028,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨26892392373217477,[5, 12, 0, 9, 6, 2, 10, 1]⟩,(.rotate 6 .terminal)⟩,⟨⟨209218864001153,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨43045220626851275,[4, 0, 9, 6, 2, 7, 10, 1, 3, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t32767 : CornerProof.Search := .done
def c32772 : Cut := ⟨32772,[(60720540704910780,61310060517579817),(332489174345336692,336026293221350912),(2652839157010665,3537118876014220),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-807270233206162,-538180155470775)]⟩
def f32772 : AnnotatedLeaf := [⟨⟨22790522263346932,[2, 10, 1, 8, 5, 12, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨1447952604426264,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨12406268519471939,[2, 7, 10, 1, 5, 12, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨35412850650682799,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 7 .terminal)⟩]
def t32772 : CornerProof.Search := .done
def c32777 : Cut := ⟨32777,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-11558711371827934,-10878787173485114),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f32777 : AnnotatedLeaf := [⟨⟨9214708182820917,[5, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨13631961118780917,[9, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22167343884530397,[4, 0, 9, 6, 2, 7, 1, 3]⟩,(.rotate 7 .terminal)⟩,⟨⟨27043580851795704,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t32777 : CornerProof.Search := .done
def c32778 : Cut := ⟨32778,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-3229080932824647,-2152720621883098),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f32778 : AnnotatedLeaf := [⟨⟨22673992379593458,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨2037468823675073,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨17387700139364039,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨29958432695295364,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t32778 : CornerProof.Search := .done
def c32779 : Cut := ⟨32779,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-6458161865649292,-2152720621883098),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f32779 : AnnotatedLeaf := [⟨⟨10252162878573839,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12256319188294803,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28981228317493617,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20567883653565675,[9, 6, 2, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t32779 : CornerProof.Search := .done
def c32782 : Cut := ⟨32782,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-6458161865649292,-2219820653451215),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f32782 : AnnotatedLeaf := [⟨⟨22673992379593458,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨2037468823675073,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨17387700139364039,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨29958432695295364,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t32782 : CornerProof.Search := .done
def c32786 : Cut := ⟨32786,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]⟩
def f32786 : AnnotatedLeaf := [⟨⟨19206829173692997,[9, 6, 2, 7, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29538848573490659,[9, 6, 2, 1, 8, 5, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8753301142860914,[2, 7, 1, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14558615147883365,[9, 6, 2, 7, 1, 3, 4, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t32786 : CornerProof.Search := .done
def c32787 : Cut := ⟨32787,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-13598483966856393,-5439393586742557),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]⟩
def f32787 : AnnotatedLeaf := [⟨⟨19206829173692997,[9, 6, 2, 7, 10, 1, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29538848573490659,[9, 6, 2, 1, 8, 5, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8753301142860914,[2, 7, 1, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14558615147883365,[9, 6, 2, 7, 1, 3, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t32787 : CornerProof.Search := .done
def c32788 : Cut := ⟨32788,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f32788 : AnnotatedLeaf := [⟨⟨33549186112921494,[0, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨24217225947982540,[9, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10510978191917764,[4, 0, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3780203785106136,[9, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t32788 : CornerProof.Search := .done
def c32789 : Cut := ⟨32789,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f32789 : AnnotatedLeaf := [⟨⟨3599038459272461,[2, 7, 1, 11, 5, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3153695506074959,[5, 9, 6, 2, 1, 11]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨44874522672272672,[2, 7, 10, 1, 5, 0, 9, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20430337400307842,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t32789 : CornerProof.Search := .done
def c32790 : Cut := ⟨32790,[(62489100142917890,63668139768255964),(334257733783343802,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]⟩
def f32790 : AnnotatedLeaf := [⟨⟨20350446332734120,[2, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6395876578399599,[4, 12, 0, 9, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨30969117769475706,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨14342153357318510,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32790 : CornerProof.Search := .done
def c32793 : Cut := ⟨32793,[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-7479166181771017),(-2690900777353873,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]⟩
def f32793 : AnnotatedLeaf := [⟨⟨35953798718559553,[4, 0, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20750444717844459,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12672605624154502,[4, 0, 9, 6, 2, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2680744977369420,[2, 1, 11, 3, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩]
def t32793 : CornerProof.Search := .done
def c32798 : Cut := ⟨32798,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2421810699618486,-2152720621883098)]⟩
def f32798 : AnnotatedLeaf := [⟨⟨19528125213688474,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18942040232952563,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18629632156100523,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14957796435186373,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t32798 : CornerProof.Search := .done
def c32802 : Cut := ⟨32802,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-2152720621883098,-1076360310941549),(-9518938776799475,-6799241983428197),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f32802 : AnnotatedLeaf := [⟨⟨20270471266436087,[4, 0, 6, 2, 10, 1, 8]⟩,(.rotate 4 .terminal)⟩,⟨⟨24030483793116855,[4, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨8006320570590865,[5, 0, 6, 2, 10, 1, 11]⟩,(.rotate 4 .terminal)⟩,⟨⟨19750318407784127,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t32802 : CornerProof.Search := .done
def c32807 : Cut := ⟨32807,[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-5439393586742557,-4759469388399738),(-3767261088295421,-2690900777353873),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f32807 : AnnotatedLeaf := [⟨⟨19644414280962674,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7849335319759083,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19534019164592807,[0, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨25029825272613370,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32807 : CornerProof.Search := .done
def c32810 : Cut := ⟨32810,[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-9518938776799475,-6799241983428197),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f32810 : AnnotatedLeaf := [⟨⟨1602331892369664,[5, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨27559890041310073,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17040281871642356,[5, 0, 6, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25855090232605841,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t32810 : CornerProof.Search := .done
def c32815 : Cut := ⟨32815,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-3399620991714099,-3059658892542689),(-3229080932824647,-2690900777353873),(-7479166181771017,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f32815 : AnnotatedLeaf := [⟨⟨11723546606692151,[2, 7, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7418085614839730,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨33561185465272251,[2, 7, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19354776351123802,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32815 : CornerProof.Search := .done
def c32816 : Cut := ⟨32816,[(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]⟩
def f32816 : AnnotatedLeaf := [⟨⟨2265944001084896,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24059183420132623,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16314304438270703,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29418162178439711,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32816 : CornerProof.Search := .done
def cuts : List Cut := [c32767,c32772,c32777,c32778,c32779,c32782,c32786,c32787,c32788,c32789,c32790,c32793,c32798,c32802,c32807,c32810,c32815,c32816]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32767,t32767,c32767.box),(f32772,t32772,c32772.box),(f32777,t32777,c32777.box),(f32778,t32778,c32778.box),(f32779,t32779,c32779.box),(f32782,t32782,c32782.box),(f32786,t32786,c32786.box),(f32787,t32787,c32787.box),(f32788,t32788,c32788.box),(f32789,t32789,c32789.box),(f32790,t32790,c32790.box),(f32793,t32793,c32793.box),(f32798,t32798,c32798.box),(f32802,t32802,c32802.box),(f32807,t32807,c32807.box),(f32810,t32810,c32810.box),(f32815,t32815,c32815.box),(f32816,t32816,c32816.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32767 : FifthStrict.CornerKernel.rawCheck f32767 t32767 c32767.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32767 : StrictCut c32767 := physical c32767 f32767 t32767 check32767
theorem check32772 : FifthStrict.CornerKernel.rawCheck f32772 t32772 c32772.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32772 : StrictCut c32772 := physical c32772 f32772 t32772 check32772
theorem check32777 : FifthStrict.CornerKernel.rawCheck f32777 t32777 c32777.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32777 : StrictCut c32777 := physical c32777 f32777 t32777 check32777
theorem check32778 : FifthStrict.CornerKernel.rawCheck f32778 t32778 c32778.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32778 : StrictCut c32778 := physical c32778 f32778 t32778 check32778
theorem check32779 : FifthStrict.CornerKernel.rawCheck f32779 t32779 c32779.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32779 : StrictCut c32779 := physical c32779 f32779 t32779 check32779
theorem check32782 : FifthStrict.CornerKernel.rawCheck f32782 t32782 c32782.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32782 : StrictCut c32782 := physical c32782 f32782 t32782 check32782
theorem check32786 : FifthStrict.CornerKernel.rawCheck f32786 t32786 c32786.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32786 : StrictCut c32786 := physical c32786 f32786 t32786 check32786
theorem check32787 : FifthStrict.CornerKernel.rawCheck f32787 t32787 c32787.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32787 : StrictCut c32787 := physical c32787 f32787 t32787 check32787
theorem check32788 : FifthStrict.CornerKernel.rawCheck f32788 t32788 c32788.box = true := check_of_batch batchCheckOK 8 rfl
theorem area32788 : StrictCut c32788 := physical c32788 f32788 t32788 check32788
theorem check32789 : FifthStrict.CornerKernel.rawCheck f32789 t32789 c32789.box = true := check_of_batch batchCheckOK 9 rfl
theorem area32789 : StrictCut c32789 := physical c32789 f32789 t32789 check32789
theorem check32790 : FifthStrict.CornerKernel.rawCheck f32790 t32790 c32790.box = true := check_of_batch batchCheckOK 10 rfl
theorem area32790 : StrictCut c32790 := physical c32790 f32790 t32790 check32790
theorem check32793 : FifthStrict.CornerKernel.rawCheck f32793 t32793 c32793.box = true := check_of_batch batchCheckOK 11 rfl
theorem area32793 : StrictCut c32793 := physical c32793 f32793 t32793 check32793
theorem check32798 : FifthStrict.CornerKernel.rawCheck f32798 t32798 c32798.box = true := check_of_batch batchCheckOK 12 rfl
theorem area32798 : StrictCut c32798 := physical c32798 f32798 t32798 check32798
theorem check32802 : FifthStrict.CornerKernel.rawCheck f32802 t32802 c32802.box = true := check_of_batch batchCheckOK 13 rfl
theorem area32802 : StrictCut c32802 := physical c32802 f32802 t32802 check32802
theorem check32807 : FifthStrict.CornerKernel.rawCheck f32807 t32807 c32807.box = true := check_of_batch batchCheckOK 14 rfl
theorem area32807 : StrictCut c32807 := physical c32807 f32807 t32807 check32807
theorem check32810 : FifthStrict.CornerKernel.rawCheck f32810 t32810 c32810.box = true := check_of_batch batchCheckOK 15 rfl
theorem area32810 : StrictCut c32810 := physical c32810 f32810 t32810 check32810
theorem check32815 : FifthStrict.CornerKernel.rawCheck f32815 t32815 c32815.box = true := check_of_batch batchCheckOK 16 rfl
theorem area32815 : StrictCut c32815 := physical c32815 f32815 t32815 check32815
theorem check32816 : FifthStrict.CornerKernel.rawCheck f32816 t32816 c32816.box = true := check_of_batch batchCheckOK 17 rfl
theorem area32816 : StrictCut c32816 := physical c32816 f32816 t32816 check32816
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32767
  · exact area32772
  · exact area32777
  · exact area32778
  · exact area32779
  · exact area32782
  · exact area32786
  · exact area32787
  · exact area32788
  · exact area32789
  · exact area32790
  · exact area32793
  · exact area32798
  · exact area32802
  · exact area32807
  · exact area32810
  · exact area32815
  · exact area32816
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0575
