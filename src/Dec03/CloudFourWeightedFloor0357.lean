import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0357
def c31084 : Cut := ⟨31084,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-10878787173485114,-8159090380113836),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-6458161865649292,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f31084 : AnnotatedLeaf := [⟨⟨3579653521725339,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16708054065319807,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨51769886450882788,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31084 : CornerProof.Search := .done
def c31085 : Cut := ⟨31085,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f31085 : AnnotatedLeaf := [⟨⟨3579653521725339,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨16708054065319807,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨51769886450882788,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31085 : CornerProof.Search := .done
def c31087 : Cut := ⟨31087,[(61310060517579817,66026219018932111),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-707954332207595),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f31087 : AnnotatedLeaf := [⟨⟨38809061717697700,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19198070683600181,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14050461636630054,[0, 9, 6, 2, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t31087 : CornerProof.Search := .done
def c31097 : Cut := ⟨31097,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f31097 : AnnotatedLeaf := [⟨⟨20584953860835524,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25197766567190477,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨26274873609901933,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31097 : CornerProof.Search := .done
def c31100 : Cut := ⟨31100,[(0,4716158501352293),(311266461089251372,312150740808254927),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12578597669342164,-12238635570170754),(12647233653563194,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f31100 : AnnotatedLeaf := [⟨⟨4265053398918553,[4, 12, 9, 7, 1, 11]⟩,(.rotate 3 .terminal)⟩,⟨⟨54920437127090298,[5, 12, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨12872103511919084,[9, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t31100 : CornerProof.Search := .done
def c31103 : Cut := ⟨31103,[(0,2358079250676146),(313035020527258482,313477160386760259),(0,3537118876014220),(-18357953355256130,-18017991256084720),(9687242798473936,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12916323731298582),(-4079545190056918,-2719696793371279),(2604822216668043,4305441243766194)]⟩
def f31103 : AnnotatedLeaf := [⟨⟨27969808832314840,[4, 2, 7, 10, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨28389887599963767,[4, 12, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15697897605649328,[4, 12, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t31103 : CornerProof.Search := .done
def c31109 : Cut := ⟨31109,[(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-11558711371827934,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4230137455116858)]⟩
def f31109 : AnnotatedLeaf := [⟨⟨10606475328662696,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5323154815668995,[9, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨56127963893596244,[9, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t31109 : CornerProof.Search := .done
def c31111 : Cut := ⟨31111,[(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(16145404664123228,16616620976878616),(-5439393586742557,-2719696793371279),(0,7164796823310053)]⟩
def f31111 : AnnotatedLeaf := [⟨⟨9269355518432485,[5, 6, 0, 1, 11]⟩,.terminal⟩,⟨⟨1669497424290763,[2, 1, 11, 5, 6]⟩,.terminal⟩,⟨⟨61118741095204686,[5, 6, 0, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t31111 : CornerProof.Search := .done
def c31118 : Cut := ⟨31118,[(4716158501352293,7074237752028440),(313035020527258482,314803579965265592),(3537118876014220,10611356628042660),(-19037877553598949,-18357953355256130),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(10985896463566850,12916323731298582),(-5439393586742557,-4079545190056918),(0,4305441243766194)]⟩
def f31118 : AnnotatedLeaf := [⟨⟨28505433609328247,[2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨120800016776161,[2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨43431360411823526,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t31118 : CornerProof.Search := .done
def c31120 : Cut := ⟨31120,[(4716158501352293,9432317002704587),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(12916323731298582,13454503886769356),(-14958332363542032,-12238635570170754),(15069044353181679,16145404664123228),(-5439393586742557,-4759469388399738),(2152720621883097,4305441243766194)]⟩
def f31120 : AnnotatedLeaf := [⟨⟨33967958044044949,[9, 0, 10, 1, 11, 8, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11471100452361692,[9, 0, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26618535541521293,[4, 2, 0, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t31120 : CornerProof.Search := .done
def c31121 : Cut := ⟨31121,[(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]⟩
def f31121 : AnnotatedLeaf := [⟨⟨14645114611534583,[5, 0, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10821543035514314,[4, 0, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨46590936390879037,[9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t31121 : CornerProof.Search := .done
def c31122 : Cut := ⟨31122,[(4716158501352293,9432317002704587),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4242301497566401)]⟩
def f31122 : AnnotatedLeaf := [⟨⟨4265053398918553,[4, 12, 9, 7, 1, 11]⟩,(.rotate 3 .terminal)⟩,⟨⟨54920437127090298,[5, 12, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨12872103511919084,[9, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t31122 : CornerProof.Search := .done
def c31152 : Cut := ⟨31152,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-13598483966856393,-10878787173485114),(-4305441243766195,-3229080932824647),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(0,1076360310941548)]⟩
def f31152 : AnnotatedLeaf := [⟨⟨14193337275922808,[2, 1, 11, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19197052202367978,[2, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨38667204559637149,[2, 7, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩]
def t31152 : CornerProof.Search := .done
def c31153 : Cut := ⟨31153,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(0,1076360310941548)]⟩
def f31153 : AnnotatedLeaf := [⟨⟨9893526684612331,[0, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11756259445625131,[4, 0, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨50407807907690472,[0, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t31153 : CornerProof.Search := .done
def c31161 : Cut := ⟨31161,[(61310060517579817,66026219018932111),(332489174345336692,334257733783343802),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2185756146445725),(-4079545190056918,-2719696793371279),(0,1076360310941548)]⟩
def f31161 : AnnotatedLeaf := [⟨⟨18533592767426864,[12, 0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨42052482463219913,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11471518807281158,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t31161 : CornerProof.Search := .done
def c31182 : Cut := ⟨31182,[(16506554754733027,17685594380071100),(261746796825052290,268821034577080730),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,8446546497417610),(-2719696793371279,0),(0,4305441243766194)]⟩
def f31182 : AnnotatedLeaf := [⟨⟨32865380009858264,[0, 9, 2, 1, 11, 5, 6, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20385340006474204,[0, 9, 7, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18806874021595466,[0, 9, 7, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t31182 : CornerProof.Search := .done
def c31183 : Cut := ⟨31183,[(16506554754733027,17685594380071100),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6996342021120065,8610882487532388),(-10878787173485114,-5439393586742557),(9089823374368641,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f31183 : AnnotatedLeaf := [⟨⟨13708857105660077,[4, 9, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨25414791239378743,[9, 2, 7, 10, 1, 8, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32933945692889114,[9, 2, 7, 1, 11, 5, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t31183 : CornerProof.Search := .done
def c31186 : Cut := ⟨31186,[(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,14148475504056880),(-10878787173485114,-2719696793371279),(4305441243766194,6458161865649291),(-10878787173485114,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f31186 : AnnotatedLeaf := [⟨⟨23243518381104265,[5, 0, 9, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25231057777294518,[5, 0, 9, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23583017879529151,[9, 2, 7, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t31186 : CornerProof.Search := .done
def cuts : List Cut := [c31084,c31085,c31087,c31097,c31100,c31103,c31109,c31111,c31118,c31120,c31121,c31122,c31152,c31153,c31161,c31182,c31183,c31186]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31084,t31084,c31084.box),(f31085,t31085,c31085.box),(f31087,t31087,c31087.box),(f31097,t31097,c31097.box),(f31100,t31100,c31100.box),(f31103,t31103,c31103.box),(f31109,t31109,c31109.box),(f31111,t31111,c31111.box),(f31118,t31118,c31118.box),(f31120,t31120,c31120.box),(f31121,t31121,c31121.box),(f31122,t31122,c31122.box),(f31152,t31152,c31152.box),(f31153,t31153,c31153.box),(f31161,t31161,c31161.box),(f31182,t31182,c31182.box),(f31183,t31183,c31183.box),(f31186,t31186,c31186.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31084 : FifthStrict.CornerKernel.rawCheck f31084 t31084 c31084.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31084 : StrictCut c31084 := physical c31084 f31084 t31084 check31084
theorem check31085 : FifthStrict.CornerKernel.rawCheck f31085 t31085 c31085.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31085 : StrictCut c31085 := physical c31085 f31085 t31085 check31085
theorem check31087 : FifthStrict.CornerKernel.rawCheck f31087 t31087 c31087.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31087 : StrictCut c31087 := physical c31087 f31087 t31087 check31087
theorem check31097 : FifthStrict.CornerKernel.rawCheck f31097 t31097 c31097.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31097 : StrictCut c31097 := physical c31097 f31097 t31097 check31097
theorem check31100 : FifthStrict.CornerKernel.rawCheck f31100 t31100 c31100.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31100 : StrictCut c31100 := physical c31100 f31100 t31100 check31100
theorem check31103 : FifthStrict.CornerKernel.rawCheck f31103 t31103 c31103.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31103 : StrictCut c31103 := physical c31103 f31103 t31103 check31103
theorem check31109 : FifthStrict.CornerKernel.rawCheck f31109 t31109 c31109.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31109 : StrictCut c31109 := physical c31109 f31109 t31109 check31109
theorem check31111 : FifthStrict.CornerKernel.rawCheck f31111 t31111 c31111.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31111 : StrictCut c31111 := physical c31111 f31111 t31111 check31111
theorem check31118 : FifthStrict.CornerKernel.rawCheck f31118 t31118 c31118.box = true := check_of_batch batchCheckOK 8 rfl
theorem area31118 : StrictCut c31118 := physical c31118 f31118 t31118 check31118
theorem check31120 : FifthStrict.CornerKernel.rawCheck f31120 t31120 c31120.box = true := check_of_batch batchCheckOK 9 rfl
theorem area31120 : StrictCut c31120 := physical c31120 f31120 t31120 check31120
theorem check31121 : FifthStrict.CornerKernel.rawCheck f31121 t31121 c31121.box = true := check_of_batch batchCheckOK 10 rfl
theorem area31121 : StrictCut c31121 := physical c31121 f31121 t31121 check31121
theorem check31122 : FifthStrict.CornerKernel.rawCheck f31122 t31122 c31122.box = true := check_of_batch batchCheckOK 11 rfl
theorem area31122 : StrictCut c31122 := physical c31122 f31122 t31122 check31122
theorem check31152 : FifthStrict.CornerKernel.rawCheck f31152 t31152 c31152.box = true := check_of_batch batchCheckOK 12 rfl
theorem area31152 : StrictCut c31152 := physical c31152 f31152 t31152 check31152
theorem check31153 : FifthStrict.CornerKernel.rawCheck f31153 t31153 c31153.box = true := check_of_batch batchCheckOK 13 rfl
theorem area31153 : StrictCut c31153 := physical c31153 f31153 t31153 check31153
theorem check31161 : FifthStrict.CornerKernel.rawCheck f31161 t31161 c31161.box = true := check_of_batch batchCheckOK 14 rfl
theorem area31161 : StrictCut c31161 := physical c31161 f31161 t31161 check31161
theorem check31182 : FifthStrict.CornerKernel.rawCheck f31182 t31182 c31182.box = true := check_of_batch batchCheckOK 15 rfl
theorem area31182 : StrictCut c31182 := physical c31182 f31182 t31182 check31182
theorem check31183 : FifthStrict.CornerKernel.rawCheck f31183 t31183 c31183.box = true := check_of_batch batchCheckOK 16 rfl
theorem area31183 : StrictCut c31183 := physical c31183 f31183 t31183 check31183
theorem check31186 : FifthStrict.CornerKernel.rawCheck f31186 t31186 c31186.box = true := check_of_batch batchCheckOK 17 rfl
theorem area31186 : StrictCut c31186 := physical c31186 f31186 t31186 check31186
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31084
  · exact area31085
  · exact area31087
  · exact area31097
  · exact area31100
  · exact area31103
  · exact area31109
  · exact area31111
  · exact area31118
  · exact area31120
  · exact area31121
  · exact area31122
  · exact area31152
  · exact area31153
  · exact area31161
  · exact area31182
  · exact area31183
  · exact area31186
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0357
