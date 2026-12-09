import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0560
def c31225 : Cut := ⟨31225,[(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(1768559438007110,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-1359848396685640,-679924198342820),(-6996342021120067,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f31225 : AnnotatedLeaf := [⟨⟨3435321800579399,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13565399443129817,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24367840298695053,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30689032495523665,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31225 : CornerProof.Search := .done
def c31229 : Cut := ⟨31229,[(66026219018932111,70742377520284405),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f31229 : AnnotatedLeaf := [⟨⟨5044858875892104,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨700792383820978,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1076424586315430,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨65235518191899422,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t31229 : CornerProof.Search := .done
def c31240 : Cut := ⟨31240,[(61310060517579817,62489100142917890),(334257733783343802,335142013502347357),(0,7074237752028440),(1359848396685639,2039772595028458),(-4843621399236970,-4305441243766195),(-4079545190056918,-1359848396685640),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31240 : AnnotatedLeaf := [⟨⟨9684143457239177,[0, 2, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨40402319574613889,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨4409235524234216,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17561895481840652,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31240 : CornerProof.Search := .done
def c31247 : Cut := ⟨31247,[(61310060517579817,62489100142917890),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-5919981710178518,-5381801554707744),(-679924198342820,0),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31247 : AnnotatedLeaf := [⟨⟨20597183372762591,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22924807233253753,[0, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15000317924658848,[0, 9, 6, 2, 7, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13535285507252742,[0, 9, 6, 2, 7, 1, 11, 3, 8, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t31247 : CornerProof.Search := .done
def c31253 : Cut := ⟨31253,[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,10611356628042660),(4079545190056917,4759469388399736),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31253 : AnnotatedLeaf := [⟨⟨20597183372762591,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨22924807233253753,[0, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15000317924658848,[0, 9, 6, 2, 7, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13535285507252742,[0, 9, 6, 2, 7, 1, 11, 3, 8, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t31253 : CornerProof.Search := .done
def c31254 : Cut := ⟨31254,[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-2039772595028460,-1359848396685640),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f31254 : AnnotatedLeaf := [⟨⟨8014639395635122,[0, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31896065114074071,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal)))⟩,⟨⟨11398790213000277,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20748099315218464,[2, 7, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t31254 : CornerProof.Search := .done
def c31260 : Cut := ⟨31260,[(62489100142917890,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31260 : AnnotatedLeaf := [⟨⟨17664184640948595,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨39936330071435966,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5011481803345218,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9445597522198155,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t31260 : CornerProof.Search := .done
def c31262 : Cut := ⟨31262,[(62489100142917890,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-5919981710178518,-5381801554707744),(-679924198342820,0),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31262 : AnnotatedLeaf := [⟨⟨20597183372762591,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22924807233253753,[0, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15000317924658848,[0, 9, 6, 2, 7, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13535285507252742,[0, 9, 6, 2, 7, 1, 11, 3, 8, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t31262 : CornerProof.Search := .done
def c31266 : Cut := ⟨31266,[(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31266 : AnnotatedLeaf := [⟨⟨11397767871254857,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24738049086374240,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19024926498107323,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨16896850582191514,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31266 : CornerProof.Search := .done
def c31267 : Cut := ⟨31267,[(63668139768255964,64847179393594037),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31267 : AnnotatedLeaf := [⟨⟨11397767871254857,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24738049086374240,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19024926498107323,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨16896850582191514,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31267 : CornerProof.Search := .done
def c31269 : Cut := ⟨31269,[(63668139768255964,64847179393594037),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31269 : AnnotatedLeaf := [⟨⟨20597183372762591,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨22924807233253753,[0, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15000317924658848,[0, 9, 6, 2, 7, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13535285507252742,[0, 9, 6, 2, 7, 1, 11, 3, 8, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t31269 : CornerProof.Search := .done
def c31271 : Cut := ⟨31271,[(63668139768255964,66026219018932111),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31271 : AnnotatedLeaf := [⟨⟨17664184640948595,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨39936330071435966,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5011481803345218,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9445597522198155,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t31271 : CornerProof.Search := .done
def c31272 : Cut := ⟨31272,[(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31272 : AnnotatedLeaf := [⟨⟨9120998669204585,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29436053862884438,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6281913752715639,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27218627753123271,[0, 9, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t31272 : CornerProof.Search := .done
def c31274 : Cut := ⟨31274,[(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(5305678314021330,8842797190035550),(2039772595028458,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31274 : AnnotatedLeaf := [⟨⟨9120998669204585,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29436053862884438,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6281913752715639,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27218627753123271,[0, 9, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t31274 : CornerProof.Search := .done
def c31276 : Cut := ⟨31276,[(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,10611356628042660),(1359848396685639,2039772595028458),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31276 : AnnotatedLeaf := [⟨⟨9120998669204585,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29436053862884438,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6281913752715639,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27218627753123271,[0, 9, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t31276 : CornerProof.Search := .done
def c31278 : Cut := ⟨31278,[(64847179393594037,66026219018932111),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-5919981710178518,-5381801554707744),(-1359848396685640,-679924198342820),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31278 : AnnotatedLeaf := [⟨⟨11397767871254857,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24738049086374240,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19024926498107323,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨16896850582191514,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31278 : CornerProof.Search := .done
def c31281 : Cut := ⟨31281,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,10611356628042660),(679924198342819,1359848396685639),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31281 : AnnotatedLeaf := [⟨⟨5256954279047252,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨32309345351679178,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19958779009723220,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14532515397478284,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t31281 : CornerProof.Search := .done
def c31282 : Cut := ⟨31282,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31282 : AnnotatedLeaf := [⟨⟨6646842658024972,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨639748865089341,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8547598482029330,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨56223404032784291,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31282 : CornerProof.Search := .done
def cuts : List Cut := [c31225,c31229,c31240,c31247,c31253,c31254,c31260,c31262,c31266,c31267,c31269,c31271,c31272,c31274,c31276,c31278,c31281,c31282]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31225,t31225,c31225.box),(f31229,t31229,c31229.box),(f31240,t31240,c31240.box),(f31247,t31247,c31247.box),(f31253,t31253,c31253.box),(f31254,t31254,c31254.box),(f31260,t31260,c31260.box),(f31262,t31262,c31262.box),(f31266,t31266,c31266.box),(f31267,t31267,c31267.box),(f31269,t31269,c31269.box),(f31271,t31271,c31271.box),(f31272,t31272,c31272.box),(f31274,t31274,c31274.box),(f31276,t31276,c31276.box),(f31278,t31278,c31278.box),(f31281,t31281,c31281.box),(f31282,t31282,c31282.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31225 : FifthStrict.CornerKernel.rawCheck f31225 t31225 c31225.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31225 : StrictCut c31225 := physical c31225 f31225 t31225 check31225
theorem check31229 : FifthStrict.CornerKernel.rawCheck f31229 t31229 c31229.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31229 : StrictCut c31229 := physical c31229 f31229 t31229 check31229
theorem check31240 : FifthStrict.CornerKernel.rawCheck f31240 t31240 c31240.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31240 : StrictCut c31240 := physical c31240 f31240 t31240 check31240
theorem check31247 : FifthStrict.CornerKernel.rawCheck f31247 t31247 c31247.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31247 : StrictCut c31247 := physical c31247 f31247 t31247 check31247
theorem check31253 : FifthStrict.CornerKernel.rawCheck f31253 t31253 c31253.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31253 : StrictCut c31253 := physical c31253 f31253 t31253 check31253
theorem check31254 : FifthStrict.CornerKernel.rawCheck f31254 t31254 c31254.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31254 : StrictCut c31254 := physical c31254 f31254 t31254 check31254
theorem check31260 : FifthStrict.CornerKernel.rawCheck f31260 t31260 c31260.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31260 : StrictCut c31260 := physical c31260 f31260 t31260 check31260
theorem check31262 : FifthStrict.CornerKernel.rawCheck f31262 t31262 c31262.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31262 : StrictCut c31262 := physical c31262 f31262 t31262 check31262
theorem check31266 : FifthStrict.CornerKernel.rawCheck f31266 t31266 c31266.box = true := check_of_batch batchCheckOK 8 rfl
theorem area31266 : StrictCut c31266 := physical c31266 f31266 t31266 check31266
theorem check31267 : FifthStrict.CornerKernel.rawCheck f31267 t31267 c31267.box = true := check_of_batch batchCheckOK 9 rfl
theorem area31267 : StrictCut c31267 := physical c31267 f31267 t31267 check31267
theorem check31269 : FifthStrict.CornerKernel.rawCheck f31269 t31269 c31269.box = true := check_of_batch batchCheckOK 10 rfl
theorem area31269 : StrictCut c31269 := physical c31269 f31269 t31269 check31269
theorem check31271 : FifthStrict.CornerKernel.rawCheck f31271 t31271 c31271.box = true := check_of_batch batchCheckOK 11 rfl
theorem area31271 : StrictCut c31271 := physical c31271 f31271 t31271 check31271
theorem check31272 : FifthStrict.CornerKernel.rawCheck f31272 t31272 c31272.box = true := check_of_batch batchCheckOK 12 rfl
theorem area31272 : StrictCut c31272 := physical c31272 f31272 t31272 check31272
theorem check31274 : FifthStrict.CornerKernel.rawCheck f31274 t31274 c31274.box = true := check_of_batch batchCheckOK 13 rfl
theorem area31274 : StrictCut c31274 := physical c31274 f31274 t31274 check31274
theorem check31276 : FifthStrict.CornerKernel.rawCheck f31276 t31276 c31276.box = true := check_of_batch batchCheckOK 14 rfl
theorem area31276 : StrictCut c31276 := physical c31276 f31276 t31276 check31276
theorem check31278 : FifthStrict.CornerKernel.rawCheck f31278 t31278 c31278.box = true := check_of_batch batchCheckOK 15 rfl
theorem area31278 : StrictCut c31278 := physical c31278 f31278 t31278 check31278
theorem check31281 : FifthStrict.CornerKernel.rawCheck f31281 t31281 c31281.box = true := check_of_batch batchCheckOK 16 rfl
theorem area31281 : StrictCut c31281 := physical c31281 f31281 t31281 check31281
theorem check31282 : FifthStrict.CornerKernel.rawCheck f31282 t31282 c31282.box = true := check_of_batch batchCheckOK 17 rfl
theorem area31282 : StrictCut c31282 := physical c31282 f31282 t31282 check31282
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31225
  · exact area31229
  · exact area31240
  · exact area31247
  · exact area31253
  · exact area31254
  · exact area31260
  · exact area31262
  · exact area31266
  · exact area31267
  · exact area31269
  · exact area31271
  · exact area31272
  · exact area31274
  · exact area31276
  · exact area31278
  · exact area31281
  · exact area31282
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0560
