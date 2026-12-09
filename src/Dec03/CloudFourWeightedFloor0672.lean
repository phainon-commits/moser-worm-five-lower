import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0672
def c27894 : Cut := ⟨27894,[(0,4716158501352293),(113187804032455044,134410517288540364),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,11388865587857037),(10878787173485113,21757574346970226),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388)]⟩
def f27894 : AnnotatedLeaf := [⟨⟨15476947461631476,[0, 5, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7453371627307894,[0, 2, 3, 11, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨25150108178944608,[0, 2, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨581354903509124,[0, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨23395811866534832,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t27894 : CornerProof.Search := .done
def c27914 : Cut := ⟨27914,[(9432317002704587,10611356628042660),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(5381801554707742,6458161865649291),(0,1359848396685639),(807270233206161,1076360310941548)]⟩
def f27914 : AnnotatedLeaf := [⟨⟨1012692598750238,[0, 9, 8, 5, 3, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21556937614476584,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩,⟨⟨12714330154309206,[0, 9, 8, 5, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨11339623085416178,[0, 9, 8, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨25434010584975728,[0, 9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t27914 : CornerProof.Search := .done
def c27947 : Cut := ⟨27947,[(4716158501352293,5895198126690366),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12211513271918862),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(2152720621883097,4305441243766194)]⟩
def f27947 : AnnotatedLeaf := [⟨⟨8319753810833283,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21621364237248301,[0, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17732786407169873,[0, 8, 10, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15356933032222463,[0, 8, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9026756550454014,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t27947 : CornerProof.Search := .done
def c27948 : Cut := ⟨27948,[(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(8610882487532388,12322344336732659),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,8159090380113834),(2152720621883097,4305441243766194)]⟩
def f27948 : AnnotatedLeaf := [⟨⟨8319753810833283,[0, 9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21621364237248301,[0, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17732786407169873,[0, 8, 10, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15356933032222463,[0, 8, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨9026756550454014,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t27948 : CornerProof.Search := .done
def c27957 : Cut := ⟨27957,[(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f27957 : AnnotatedLeaf := [⟨⟨27215825910475667,[9, 2, 10, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨24537196036983,[0, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨16403768824870881,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9845377656161000,[2, 10, 1, 3, 4, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18568084450383403,[4, 0, 6, 2, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t27957 : CornerProof.Search := .done
def c27961 : Cut := ⟨27961,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-8159090380113836,-7479166181771017),(-2690900777353873,-2152720621883098),(-10198862975142295,-8159090380113836),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f27961 : AnnotatedLeaf := [⟨⟨7686482354673681,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨12595708955599678,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14634556891605891,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18710649698322153,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨18430196137726531,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27961 : CornerProof.Search := .done
def c27964 : Cut := ⟨27964,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-3229080932824647,-1076360310941549),(-4079545190056918,-2719696793371279),(-538180155470775,0)]⟩
def f27964 : AnnotatedLeaf := [⟨⟨994524141104703,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12404565294121665,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨23197753810497243,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16127527030927230,[2, 10, 1, 4, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨19333223761277093,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27964 : CornerProof.Search := .done
def c27966 : Cut := ⟨27966,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-12238635570170754,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f27966 : AnnotatedLeaf := [⟨⟨13959182219027300,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22830514781668220,[4, 0, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5010478247211092,[9, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4921926453813652,[2, 7, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25335492336207670,[2, 7, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩]
def t27966 : CornerProof.Search := .done
def c27968 : Cut := ⟨27968,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-14958332363542032,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4087730032019701,0),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f27968 : AnnotatedLeaf := [⟨⟨3346129706658916,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26491353770420516,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19409610594974430,[4, 0, 9, 6, 2, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8207368688096239,[5, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14603131277777832,[9, 2, 7, 1, 11, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t27968 : CornerProof.Search := .done
def c27970 : Cut := ⟨27970,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-6799241983428197),(-4305441243766195,-2239992456326193),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f27970 : AnnotatedLeaf := [⟨⟨8078119405808603,[2, 7, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨43807480948632773,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12174219215606185,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1040259312213358,[2, 1, 11, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6957515155667014,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27970 : CornerProof.Search := .done
def c27993 : Cut := ⟨27993,[(58951981266903670,60131020892241743),(330720614907329582,339563412097365133),(1768559438007110,3537118876014220),(-3399620991714099,-2719696793371279),(-4305441243766195,-3229080932824647),(-9518938776799475,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f27993 : AnnotatedLeaf := [⟨⟨2879243550435164,[0, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10627764971621749,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11406877763987980,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17015300817841399,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30128406934041642,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t27993 : CornerProof.Search := .done
def c27994 : Cut := ⟨27994,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]⟩
def f27994 : AnnotatedLeaf := [⟨⟨9775133886105061,[2, 7, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6806851726926110,[0, 9, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17764317279347079,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨20366040224236234,[2, 7, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17345250921313451,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27994 : CornerProof.Search := .done
def c27996 : Cut := ⟨27996,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f27996 : AnnotatedLeaf := [⟨⟨9775133886105061,[2, 7, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6806851726926110,[0, 9, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨17764317279347079,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨20366040224236234,[2, 7, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17345250921313451,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27996 : CornerProof.Search := .done
def c28005 : Cut := ⟨28005,[(60131020892241743,61310060517579817),(332489174345336692,337794852659358022),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-9518938776799475,-6799241983428197),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f28005 : AnnotatedLeaf := [⟨⟨33057374115522778,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1472992475712248,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4935138511767947,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8998845410690238,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23593243524234723,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t28005 : CornerProof.Search := .done
def c28013 : Cut := ⟨28013,[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-9518938776799475,-6799241983428197),(-3229080932824647,-1076360310941549),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f28013 : AnnotatedLeaf := [⟨⟨1210610093817671,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨940417967239068,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11341833596228480,[4, 12, 0, 9, 6, 2, 1, 11, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨28897138186115265,[2, 7, 1, 11, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29667594194527449,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28013 : CornerProof.Search := .done
def c28015 : Cut := ⟨28015,[(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-19037877553598949,-10878787173485114),(-6458161865649292,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f28015 : AnnotatedLeaf := [⟨⟨17119293960253666,[0, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14597336967922923,[0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8940514563144908,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21440123031169066,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9960325515437371,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t28015 : CornerProof.Search := .done
def c28016 : Cut := ⟨28016,[(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-6799241983428197,-6119317785085377),(-2690900777353873,-2152720621883098),(-10878787173485114,-6799241983428197),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]⟩
def f28016 : AnnotatedLeaf := [⟨⟨2254827385556345,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7543777181911477,[9, 2, 1, 11, 8, 5, 0]⟩,.terminal⟩,⟨⟨19155642864802202,[9, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨25915108876177477,[2, 1, 11, 3, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17188237729480433,[2, 7, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t28016 : CornerProof.Search := .done
def c28019 : Cut := ⟨28019,[(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f28019 : AnnotatedLeaf := [⟨⟨19540964579909340,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2487092862204213,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10074505168703704,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15906279448638137,[2, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24048751978472539,[2, 7, 10, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t28019 : CornerProof.Search := .done
def cuts : List Cut := [c27894,c27914,c27947,c27948,c27957,c27961,c27964,c27966,c27968,c27970,c27993,c27994,c27996,c28005,c28013,c28015,c28016,c28019]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27894,t27894,c27894.box),(f27914,t27914,c27914.box),(f27947,t27947,c27947.box),(f27948,t27948,c27948.box),(f27957,t27957,c27957.box),(f27961,t27961,c27961.box),(f27964,t27964,c27964.box),(f27966,t27966,c27966.box),(f27968,t27968,c27968.box),(f27970,t27970,c27970.box),(f27993,t27993,c27993.box),(f27994,t27994,c27994.box),(f27996,t27996,c27996.box),(f28005,t28005,c28005.box),(f28013,t28013,c28013.box),(f28015,t28015,c28015.box),(f28016,t28016,c28016.box),(f28019,t28019,c28019.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27894 : FifthStrict.CornerKernel.rawCheck f27894 t27894 c27894.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27894 : StrictCut c27894 := physical c27894 f27894 t27894 check27894
theorem check27914 : FifthStrict.CornerKernel.rawCheck f27914 t27914 c27914.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27914 : StrictCut c27914 := physical c27914 f27914 t27914 check27914
theorem check27947 : FifthStrict.CornerKernel.rawCheck f27947 t27947 c27947.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27947 : StrictCut c27947 := physical c27947 f27947 t27947 check27947
theorem check27948 : FifthStrict.CornerKernel.rawCheck f27948 t27948 c27948.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27948 : StrictCut c27948 := physical c27948 f27948 t27948 check27948
theorem check27957 : FifthStrict.CornerKernel.rawCheck f27957 t27957 c27957.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27957 : StrictCut c27957 := physical c27957 f27957 t27957 check27957
theorem check27961 : FifthStrict.CornerKernel.rawCheck f27961 t27961 c27961.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27961 : StrictCut c27961 := physical c27961 f27961 t27961 check27961
theorem check27964 : FifthStrict.CornerKernel.rawCheck f27964 t27964 c27964.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27964 : StrictCut c27964 := physical c27964 f27964 t27964 check27964
theorem check27966 : FifthStrict.CornerKernel.rawCheck f27966 t27966 c27966.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27966 : StrictCut c27966 := physical c27966 f27966 t27966 check27966
theorem check27968 : FifthStrict.CornerKernel.rawCheck f27968 t27968 c27968.box = true := check_of_batch batchCheckOK 8 rfl
theorem area27968 : StrictCut c27968 := physical c27968 f27968 t27968 check27968
theorem check27970 : FifthStrict.CornerKernel.rawCheck f27970 t27970 c27970.box = true := check_of_batch batchCheckOK 9 rfl
theorem area27970 : StrictCut c27970 := physical c27970 f27970 t27970 check27970
theorem check27993 : FifthStrict.CornerKernel.rawCheck f27993 t27993 c27993.box = true := check_of_batch batchCheckOK 10 rfl
theorem area27993 : StrictCut c27993 := physical c27993 f27993 t27993 check27993
theorem check27994 : FifthStrict.CornerKernel.rawCheck f27994 t27994 c27994.box = true := check_of_batch batchCheckOK 11 rfl
theorem area27994 : StrictCut c27994 := physical c27994 f27994 t27994 check27994
theorem check27996 : FifthStrict.CornerKernel.rawCheck f27996 t27996 c27996.box = true := check_of_batch batchCheckOK 12 rfl
theorem area27996 : StrictCut c27996 := physical c27996 f27996 t27996 check27996
theorem check28005 : FifthStrict.CornerKernel.rawCheck f28005 t28005 c28005.box = true := check_of_batch batchCheckOK 13 rfl
theorem area28005 : StrictCut c28005 := physical c28005 f28005 t28005 check28005
theorem check28013 : FifthStrict.CornerKernel.rawCheck f28013 t28013 c28013.box = true := check_of_batch batchCheckOK 14 rfl
theorem area28013 : StrictCut c28013 := physical c28013 f28013 t28013 check28013
theorem check28015 : FifthStrict.CornerKernel.rawCheck f28015 t28015 c28015.box = true := check_of_batch batchCheckOK 15 rfl
theorem area28015 : StrictCut c28015 := physical c28015 f28015 t28015 check28015
theorem check28016 : FifthStrict.CornerKernel.rawCheck f28016 t28016 c28016.box = true := check_of_batch batchCheckOK 16 rfl
theorem area28016 : StrictCut c28016 := physical c28016 f28016 t28016 check28016
theorem check28019 : FifthStrict.CornerKernel.rawCheck f28019 t28019 c28019.box = true := check_of_batch batchCheckOK 17 rfl
theorem area28019 : StrictCut c28019 := physical c28019 f28019 t28019 check28019
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27894
  · exact area27914
  · exact area27947
  · exact area27948
  · exact area27957
  · exact area27961
  · exact area27964
  · exact area27966
  · exact area27968
  · exact area27970
  · exact area27993
  · exact area27994
  · exact area27996
  · exact area28005
  · exact area28013
  · exact area28015
  · exact area28016
  · exact area28019
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0672
