import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0574
def c32689 : Cut := ⟨32689,[(9432317002704587,11790396253380733),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(10763603109415485,12916323731298582),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(3229080932824645,4305441243766194)]⟩
def f32689 : AnnotatedLeaf := [⟨⟨30351643089976635,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨24111746120386528,[0, 9, 2, 1, 3, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1969415255934466,[4, 0, 8, 1, 11, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15624789571630304,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t32689 : CornerProof.Search := .done
def c32695 : Cut := ⟨32695,[(9432317002704587,14148475504056880),(120262041784483484,134410517288540364),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,12916323731298582),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]⟩
def f32695 : AnnotatedLeaf := [⟨⟨30643183401358836,[0, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨29066186454649749,[0, 8, 10, 3, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8965632759562619,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3382591422356730,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t32695 : CornerProof.Search := .done
def c32698 : Cut := ⟨32698,[(11790396253380733,14148475504056880),(130873398412526144,141484755040568805),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,1359848396685639),(2152720621883097,3229080932824645)]⟩
def f32698 : AnnotatedLeaf := [⟨⟨33930043643905200,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨7122552914690129,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨23822104039798273,[0, 8, 10, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨7182893439534331,[0, 9, 8, 5, 3, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t32698 : CornerProof.Search := .done
def c32707 : Cut := ⟨32707,[(58951981266903670,61310060517579817),(213995691998860318,215764251436867428),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-7534522176590841,-6996342021120067),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f32707 : AnnotatedLeaf := [⟨⟨36699289869709633,[0, 7, 2, 8, 10, 1, 11, 5, 4, 12]⟩,(.cut 4 9 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨23492536407167360,[0, 9, 2, 10, 1, 11, 5, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2910290213375798,[0, 9, 7, 2, 8, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8955477547675143,[0, 9, 7, 2, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32707 : CornerProof.Search := .done
def c32738 : Cut := ⟨32738,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f32738 : AnnotatedLeaf := [⟨⟨5181433380867079,[4, 0, 6, 2, 10, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22430702667518539,[5, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨16877426881257838,[2, 7, 1, 4, 9]⟩,.terminal⟩,⟨⟨27568031108284478,[4, 0, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t32738 : CornerProof.Search := .done
def c32739 : Cut := ⟨32739,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f32739 : AnnotatedLeaf := [⟨⟨12953944857030596,[9, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14788633090674211,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20781407382349843,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23533608707873284,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t32739 : CornerProof.Search := .done
def c32744 : Cut := ⟨32744,[(58951981266903670,59541501079572706),(333373454064340247,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-7479166181771017),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-538180155470775,0)]⟩
def f32744 : AnnotatedLeaf := [⟨⟨10693762644794747,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨23742608493045954,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1058881731642450,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨36562341168444782,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32744 : CornerProof.Search := .done
def c32746 : Cut := ⟨32746,[(58951981266903670,60131020892241743),(334257733783343802,339563412097365133),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-4305441243766195,-2306728597044420),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f32746 : AnnotatedLeaf := [⟨⟨10693762644794747,[0, 6, 2, 10, 1, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨23742608493045954,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1058881731642450,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨36562341168444782,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32746 : CornerProof.Search := .done
def c32749 : Cut := ⟨32749,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-13598483966856393,-12238635570170754),(-4305441243766195,-2503639663695925),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f32749 : AnnotatedLeaf := [⟨⟨15540176214436854,[0, 9, 2, 10, 1, 8, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4666973000086522,[0, 9, 2, 10, 1, 5, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24771858725669618,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨27078586097734940,[2, 10, 1, 11, 8, 4, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t32749 : CornerProof.Search := .done
def c32750 : Cut := ⟨32750,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f32750 : AnnotatedLeaf := [⟨⟨10693762644794747,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨23742608493045954,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1058881731642450,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨36562341168444782,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32750 : CornerProof.Search := .done
def c32751 : Cut := ⟨32751,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-10878787173485114,-9518938776799475),(-5381801554707744,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f32751 : AnnotatedLeaf := [⟨⟨10693762644794747,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨23742608493045954,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1058881731642450,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨36562341168444782,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32751 : CornerProof.Search := .done
def c32752 : Cut := ⟨32752,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-9518938776799475,-5439393586742557),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f32752 : AnnotatedLeaf := [⟨⟨10693762644794747,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨23742608493045954,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1058881731642450,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨36562341168444782,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32752 : CornerProof.Search := .done
def c32753 : Cut := ⟨32753,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-9518938776799475,-5439393586742557),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f32753 : AnnotatedLeaf := [⟨⟨10693762644794747,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨23742608493045954,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1058881731642450,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨36562341168444782,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32753 : CornerProof.Search := .done
def c32755 : Cut := ⟨32755,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-9518938776799475,-5439393586742557),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-2152720621883098,0)]⟩
def f32755 : AnnotatedLeaf := [⟨⟨10693762644794747,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨23742608493045954,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1058881731642450,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨36562341168444782,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32755 : CornerProof.Search := .done
def c32758 : Cut := ⟨32758,[(58951981266903670,61310060517579817),(338679132378361577,339563412097365133),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-5381801554707744,-4305441243766195),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f32758 : AnnotatedLeaf := [⟨⟨8899319741036582,[0, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨3922563578133634,[4, 0, 2, 7, 10, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨1920558475825079,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨57315152242932639,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t32758 : CornerProof.Search := .done
def c32760 : Cut := ⟨32760,[(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1883630544147711,-1614540466412324),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f32760 : AnnotatedLeaf := [⟨⟨128619994982913,[5, 12, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨22420273893628344,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨30594553357872748,[5, 12, 0, 9, 6, 2, 1]⟩,(.rotate 6 .terminal)⟩,⟨⟨18914146791443928,[0, 9, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩]
def t32760 : CornerProof.Search := .done
def c32762 : Cut := ⟨32762,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-7479166181771017,-6799241983428197),(-2690900777353873,-2152720621883098),(-10198862975142295,-8159090380113836),(-3229080932824647,-2358888207064714),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f32762 : AnnotatedLeaf := [⟨⟨30199029254793115,[2, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15597390304390939,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20876640644185407,[2, 7, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5384533834558472,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t32762 : CornerProof.Search := .done
def c32764 : Cut := ⟨32764,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-2719696793371279,-2039772595028460),(-3767261088295421,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f32764 : AnnotatedLeaf := [⟨⟨240552964412805,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22845576692304530,[2, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16993982472578401,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31977481908632198,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩]
def t32764 : CornerProof.Search := .done
def cuts : List Cut := [c32689,c32695,c32698,c32707,c32738,c32739,c32744,c32746,c32749,c32750,c32751,c32752,c32753,c32755,c32758,c32760,c32762,c32764]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32689,t32689,c32689.box),(f32695,t32695,c32695.box),(f32698,t32698,c32698.box),(f32707,t32707,c32707.box),(f32738,t32738,c32738.box),(f32739,t32739,c32739.box),(f32744,t32744,c32744.box),(f32746,t32746,c32746.box),(f32749,t32749,c32749.box),(f32750,t32750,c32750.box),(f32751,t32751,c32751.box),(f32752,t32752,c32752.box),(f32753,t32753,c32753.box),(f32755,t32755,c32755.box),(f32758,t32758,c32758.box),(f32760,t32760,c32760.box),(f32762,t32762,c32762.box),(f32764,t32764,c32764.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32689 : FifthStrict.CornerKernel.rawCheck f32689 t32689 c32689.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32689 : StrictCut c32689 := physical c32689 f32689 t32689 check32689
theorem check32695 : FifthStrict.CornerKernel.rawCheck f32695 t32695 c32695.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32695 : StrictCut c32695 := physical c32695 f32695 t32695 check32695
theorem check32698 : FifthStrict.CornerKernel.rawCheck f32698 t32698 c32698.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32698 : StrictCut c32698 := physical c32698 f32698 t32698 check32698
theorem check32707 : FifthStrict.CornerKernel.rawCheck f32707 t32707 c32707.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32707 : StrictCut c32707 := physical c32707 f32707 t32707 check32707
theorem check32738 : FifthStrict.CornerKernel.rawCheck f32738 t32738 c32738.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32738 : StrictCut c32738 := physical c32738 f32738 t32738 check32738
theorem check32739 : FifthStrict.CornerKernel.rawCheck f32739 t32739 c32739.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32739 : StrictCut c32739 := physical c32739 f32739 t32739 check32739
theorem check32744 : FifthStrict.CornerKernel.rawCheck f32744 t32744 c32744.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32744 : StrictCut c32744 := physical c32744 f32744 t32744 check32744
theorem check32746 : FifthStrict.CornerKernel.rawCheck f32746 t32746 c32746.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32746 : StrictCut c32746 := physical c32746 f32746 t32746 check32746
theorem check32749 : FifthStrict.CornerKernel.rawCheck f32749 t32749 c32749.box = true := check_of_batch batchCheckOK 8 rfl
theorem area32749 : StrictCut c32749 := physical c32749 f32749 t32749 check32749
theorem check32750 : FifthStrict.CornerKernel.rawCheck f32750 t32750 c32750.box = true := check_of_batch batchCheckOK 9 rfl
theorem area32750 : StrictCut c32750 := physical c32750 f32750 t32750 check32750
theorem check32751 : FifthStrict.CornerKernel.rawCheck f32751 t32751 c32751.box = true := check_of_batch batchCheckOK 10 rfl
theorem area32751 : StrictCut c32751 := physical c32751 f32751 t32751 check32751
theorem check32752 : FifthStrict.CornerKernel.rawCheck f32752 t32752 c32752.box = true := check_of_batch batchCheckOK 11 rfl
theorem area32752 : StrictCut c32752 := physical c32752 f32752 t32752 check32752
theorem check32753 : FifthStrict.CornerKernel.rawCheck f32753 t32753 c32753.box = true := check_of_batch batchCheckOK 12 rfl
theorem area32753 : StrictCut c32753 := physical c32753 f32753 t32753 check32753
theorem check32755 : FifthStrict.CornerKernel.rawCheck f32755 t32755 c32755.box = true := check_of_batch batchCheckOK 13 rfl
theorem area32755 : StrictCut c32755 := physical c32755 f32755 t32755 check32755
theorem check32758 : FifthStrict.CornerKernel.rawCheck f32758 t32758 c32758.box = true := check_of_batch batchCheckOK 14 rfl
theorem area32758 : StrictCut c32758 := physical c32758 f32758 t32758 check32758
theorem check32760 : FifthStrict.CornerKernel.rawCheck f32760 t32760 c32760.box = true := check_of_batch batchCheckOK 15 rfl
theorem area32760 : StrictCut c32760 := physical c32760 f32760 t32760 check32760
theorem check32762 : FifthStrict.CornerKernel.rawCheck f32762 t32762 c32762.box = true := check_of_batch batchCheckOK 16 rfl
theorem area32762 : StrictCut c32762 := physical c32762 f32762 t32762 check32762
theorem check32764 : FifthStrict.CornerKernel.rawCheck f32764 t32764 c32764.box = true := check_of_batch batchCheckOK 17 rfl
theorem area32764 : StrictCut c32764 := physical c32764 f32764 t32764 check32764
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32689
  · exact area32695
  · exact area32698
  · exact area32707
  · exact area32738
  · exact area32739
  · exact area32744
  · exact area32746
  · exact area32749
  · exact area32750
  · exact area32751
  · exact area32752
  · exact area32753
  · exact area32755
  · exact area32758
  · exact area32760
  · exact area32762
  · exact area32764
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0574
