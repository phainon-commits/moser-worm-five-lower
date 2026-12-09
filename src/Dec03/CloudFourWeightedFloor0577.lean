import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0577
def c32931 : Cut := ⟨32931,[(61310060517579817,61899580330248853),(334257733783343802,336026293221350912),(3094979016512442,3537118876014220),(-5099431487571148,-4759469388399738),(-1883630544147711,-1614540466412324),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f32931 : AnnotatedLeaf := [⟨⟨35366889686441318,[0, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨1734793711899718,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7173767568595978,[2, 10, 1, 3, 4, 12, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨27782143070990920,[2, 7, 1, 3, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t32931 : CornerProof.Search := .done
def c32947 : Cut := ⟨32947,[(61899580330248853,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-5439393586742557,-5099431487571148),(-2152720621883098,-1614540466412324),(-8839014578456656,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f32947 : AnnotatedLeaf := [⟨⟨21083321927954921,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15579659956917155,[0, 9, 6, 2, 1, 11, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10712171785498132,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨24682440367557726,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t32947 : CornerProof.Search := .done
def c32949 : Cut := ⟨32949,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-2152720621883098,-1614540466412324),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(0,1076360310941548)]⟩
def f32949 : AnnotatedLeaf := [⟨⟨16396690751523724,[2, 7, 10, 1, 5, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22376293203239598,[0, 6, 2, 1, 11, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨16745992532695965,[0, 6, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16538617550468648,[0, 2, 7, 10, 1, 3, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩]
def t32949 : CornerProof.Search := .done
def c32954 : Cut := ⟨32954,[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f32954 : AnnotatedLeaf := [⟨⟨25644070170570592,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨7400823281421959,[9, 2, 7, 1, 11, 8, 5, 0]⟩,.terminal⟩,⟨⟨34018449843012091,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4994250742923291,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32954 : CornerProof.Search := .done
def c32955 : Cut := ⟨32955,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,884279719003555),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,2421810699618484)]⟩
def f32955 : AnnotatedLeaf := [⟨⟨19109405812551073,[12, 9, 0, 6, 2, 1, 11, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨4686909534916966,[12, 0, 2, 7, 1, 11, 5]⟩,.terminal⟩,⟨⟨13953650083261815,[12, 0, 2, 7, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨34307628607198080,[2, 7, 1, 11, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t32955 : CornerProof.Search := .done
def c32958 : Cut := ⟨32958,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f32958 : AnnotatedLeaf := [⟨⟨8242359415208124,[2, 10, 1, 11, 5, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4366423801773274,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18633363442434995,[0, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨40815447378511541,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t32958 : CornerProof.Search := .done
def c32977 : Cut := ⟨32977,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,-538180155470775)]⟩
def f32977 : AnnotatedLeaf := [⟨⟨23786501535505638,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3207458610581684,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨22154815324879960,[0, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22908818566960652,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t32977 : CornerProof.Search := .done
def c32980 : Cut := ⟨32980,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(2719696793371278,5439393586742556),(-7307233069444825,-6458161865649292),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1614540466412324,-1076360310941549)]⟩
def f32980 : AnnotatedLeaf := [⟨⟨16345620740728497,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9555683655714873,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20838827649919298,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25317461991565266,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32980 : CornerProof.Search := .done
def c32981 : Cut := ⟨32981,[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(3537118876014220,5305678314021330),(0,679924198342819),(-3767261088295421,-3229080932824647),(-4759469388399738,-3399620991714099),(-4305441243766195,-3327905040743902),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f32981 : AnnotatedLeaf := [⟨⟨34927973478004892,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3074335955665838,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9708750630908722,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24346533973348482,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32981 : CornerProof.Search := .done
def c32988 : Cut := ⟨32988,[(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-4079545190056918,-1359848396685640),(-6145847679842283,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f32988 : AnnotatedLeaf := [⟨⟨16098594898114685,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨23082408409474564,[0, 9, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9730009052593041,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23146581677745644,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t32988 : CornerProof.Search := .done
def c32989 : Cut := ⟨32989,[(61310060517579817,62489100142917890),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-3229080932824647,-2690900777353873),(-4079545190056918,-1359848396685640),(-6389456390886008,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f32989 : AnnotatedLeaf := [⟨⟨16098594898114685,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨23082408409474564,[0, 9, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9730009052593041,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23146581677745644,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t32989 : CornerProof.Search := .done
def c32994 : Cut := ⟨32994,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f32994 : AnnotatedLeaf := [⟨⟨21900334419932605,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨21963665551102163,[0, 6, 2, 10, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨3186818145115084,[0, 6, 2, 10, 1, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨25006775921778082,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t32994 : CornerProof.Search := .done
def c32997 : Cut := ⟨32997,[(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-2039772595028460,-1359848396685640),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f32997 : AnnotatedLeaf := [⟨⟨16263287933607922,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14394468972029896,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2911553380088993,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨38488283752201123,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32997 : CornerProof.Search := .done
def c33000 : Cut := ⟨33000,[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-679924198342820,0),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,679924198342819),(-1614540466412324,-1076360310941549)]⟩
def f33000 : AnnotatedLeaf := [⟨⟨9256235631998029,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2659644931248791,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨16777093382916269,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨43364620091764845,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩]
def t33000 : CornerProof.Search := .done
def c33005 : Cut := ⟨33005,[(61310060517579817,66026219018932111),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-2039772595028460,-1359848396685640),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33005 : AnnotatedLeaf := [⟨⟨16263287933607922,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14394468972029896,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2911553380088993,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨38488283752201123,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33005 : CornerProof.Search := .done
def c33010 : Cut := ⟨33010,[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-4843621399236970,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,679924198342819),(-2152720621883098,-1614540466412324)]⟩
def f33010 : AnnotatedLeaf := [⟨⟨21900334419932605,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨21963665551102163,[0, 6, 2, 10, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨3186818145115084,[0, 6, 2, 10, 1, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨25006775921778082,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t33010 : CornerProof.Search := .done
def c33028 : Cut := ⟨33028,[(64847179393594037,66026219018932111),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(5099431487571146,5439393586742556),(-6996342021120067,-6458161865649292),(-339962099171410,0),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f33028 : AnnotatedLeaf := [⟨⟨15585499071992424,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7158456331495467,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17155419602679017,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32158219031761026,[2, 7, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t33028 : CornerProof.Search := .done
def c33031 : Cut := ⟨33031,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(2039772595028458,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-3229080932824647,0)]⟩
def f33031 : AnnotatedLeaf := [⟨⟨16108203922394831,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34839007318425209,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1950824682933641,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19159558114174253,[2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t33031 : CornerProof.Search := .done
def cuts : List Cut := [c32931,c32947,c32949,c32954,c32955,c32958,c32977,c32980,c32981,c32988,c32989,c32994,c32997,c33000,c33005,c33010,c33028,c33031]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32931,t32931,c32931.box),(f32947,t32947,c32947.box),(f32949,t32949,c32949.box),(f32954,t32954,c32954.box),(f32955,t32955,c32955.box),(f32958,t32958,c32958.box),(f32977,t32977,c32977.box),(f32980,t32980,c32980.box),(f32981,t32981,c32981.box),(f32988,t32988,c32988.box),(f32989,t32989,c32989.box),(f32994,t32994,c32994.box),(f32997,t32997,c32997.box),(f33000,t33000,c33000.box),(f33005,t33005,c33005.box),(f33010,t33010,c33010.box),(f33028,t33028,c33028.box),(f33031,t33031,c33031.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32931 : FifthStrict.CornerKernel.rawCheck f32931 t32931 c32931.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32931 : StrictCut c32931 := physical c32931 f32931 t32931 check32931
theorem check32947 : FifthStrict.CornerKernel.rawCheck f32947 t32947 c32947.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32947 : StrictCut c32947 := physical c32947 f32947 t32947 check32947
theorem check32949 : FifthStrict.CornerKernel.rawCheck f32949 t32949 c32949.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32949 : StrictCut c32949 := physical c32949 f32949 t32949 check32949
theorem check32954 : FifthStrict.CornerKernel.rawCheck f32954 t32954 c32954.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32954 : StrictCut c32954 := physical c32954 f32954 t32954 check32954
theorem check32955 : FifthStrict.CornerKernel.rawCheck f32955 t32955 c32955.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32955 : StrictCut c32955 := physical c32955 f32955 t32955 check32955
theorem check32958 : FifthStrict.CornerKernel.rawCheck f32958 t32958 c32958.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32958 : StrictCut c32958 := physical c32958 f32958 t32958 check32958
theorem check32977 : FifthStrict.CornerKernel.rawCheck f32977 t32977 c32977.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32977 : StrictCut c32977 := physical c32977 f32977 t32977 check32977
theorem check32980 : FifthStrict.CornerKernel.rawCheck f32980 t32980 c32980.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32980 : StrictCut c32980 := physical c32980 f32980 t32980 check32980
theorem check32981 : FifthStrict.CornerKernel.rawCheck f32981 t32981 c32981.box = true := check_of_batch batchCheckOK 8 rfl
theorem area32981 : StrictCut c32981 := physical c32981 f32981 t32981 check32981
theorem check32988 : FifthStrict.CornerKernel.rawCheck f32988 t32988 c32988.box = true := check_of_batch batchCheckOK 9 rfl
theorem area32988 : StrictCut c32988 := physical c32988 f32988 t32988 check32988
theorem check32989 : FifthStrict.CornerKernel.rawCheck f32989 t32989 c32989.box = true := check_of_batch batchCheckOK 10 rfl
theorem area32989 : StrictCut c32989 := physical c32989 f32989 t32989 check32989
theorem check32994 : FifthStrict.CornerKernel.rawCheck f32994 t32994 c32994.box = true := check_of_batch batchCheckOK 11 rfl
theorem area32994 : StrictCut c32994 := physical c32994 f32994 t32994 check32994
theorem check32997 : FifthStrict.CornerKernel.rawCheck f32997 t32997 c32997.box = true := check_of_batch batchCheckOK 12 rfl
theorem area32997 : StrictCut c32997 := physical c32997 f32997 t32997 check32997
theorem check33000 : FifthStrict.CornerKernel.rawCheck f33000 t33000 c33000.box = true := check_of_batch batchCheckOK 13 rfl
theorem area33000 : StrictCut c33000 := physical c33000 f33000 t33000 check33000
theorem check33005 : FifthStrict.CornerKernel.rawCheck f33005 t33005 c33005.box = true := check_of_batch batchCheckOK 14 rfl
theorem area33005 : StrictCut c33005 := physical c33005 f33005 t33005 check33005
theorem check33010 : FifthStrict.CornerKernel.rawCheck f33010 t33010 c33010.box = true := check_of_batch batchCheckOK 15 rfl
theorem area33010 : StrictCut c33010 := physical c33010 f33010 t33010 check33010
theorem check33028 : FifthStrict.CornerKernel.rawCheck f33028 t33028 c33028.box = true := check_of_batch batchCheckOK 16 rfl
theorem area33028 : StrictCut c33028 := physical c33028 f33028 t33028 check33028
theorem check33031 : FifthStrict.CornerKernel.rawCheck f33031 t33031 c33031.box = true := check_of_batch batchCheckOK 17 rfl
theorem area33031 : StrictCut c33031 := physical c33031 f33031 t33031 check33031
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32931
  · exact area32947
  · exact area32949
  · exact area32954
  · exact area32955
  · exact area32958
  · exact area32977
  · exact area32980
  · exact area32981
  · exact area32988
  · exact area32989
  · exact area32994
  · exact area32997
  · exact area33000
  · exact area33005
  · exact area33010
  · exact area33028
  · exact area33031
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0577
