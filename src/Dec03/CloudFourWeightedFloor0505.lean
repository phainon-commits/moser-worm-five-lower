import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0505
def c19465 : Cut := ⟨19465,[(63668139768255964,64847179393594037),(311266461089251372,318340698841279812),(0,7074237752028440),(17678029156913308,18357953355256127),(-5919981710178518,-5381801554707744),(8159090380113834,10878787173485113),(-10763603109415486,-8879375568101171),(0,5439393586742556),(-2152720621883098,0)]⟩
def f19465 : AnnotatedLeaf := [⟨⟨12278837762892408,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14102316212804324,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36590998870443978,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9085441191787225,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t19465 : CornerProof.Search := .done
def c19499 : Cut := ⟨19499,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f19499 : AnnotatedLeaf := [⟨⟨374930793874087,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨136163992861740,[6, 7, 10, 1, 4, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨35095074715420,[2, 7, 10, 1, 8, 4, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨71511404176476687,[4, 5, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t19499 : CornerProof.Search := .done
def c19502 : Cut := ⟨19502,[(56593902016227524,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(10878787173485113,11218749272656522),(-6458161865649292,-5381801554707744),(3739583090885507,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f19502 : AnnotatedLeaf := [⟨⟨20643662425231248,[0, 9, 2, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29783709429101120,[2, 7, 10, 1, 3, 4, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨997925618833338,[0, 9, 2, 7, 10, 1, 3, 8, 4, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20632296564762229,[0, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t19502 : CornerProof.Search := .done
def c19510 : Cut := ⟨19510,[(58951981266903670,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(10878787173485113,11048768223070817),(-6458161865649292,-5381801554707744),(3909564140471212,4079545190056917),(-6458161865649292,-6189071787913905),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f19510 : AnnotatedLeaf := [⟨⟨6440113593630497,[0, 9, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17777471104895172,[0, 9, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨29079877008149108,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18760132331253157,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t19510 : CornerProof.Search := .done
def c19511 : Cut := ⟨19511,[(58951981266903670,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(10878787173485113,11048768223070817),(-6458161865649292,-5381801554707744),(3909564140471212,4079545190056917),(-6189071787913905,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f19511 : AnnotatedLeaf := [⟨⟨6440113593630497,[0, 9, 2, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨17777471104895172,[0, 9, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨29079877008149108,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18760132331253157,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t19511 : CornerProof.Search := .done
def c19517 : Cut := ⟨19517,[(61310060517579817,66026219018932111),(336026293221350912,337794852659358022),(0,3537118876014220),(10878787173485113,11218749272656522),(-6458161865649292,-5381801554707744),(3739583090885507,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f19517 : AnnotatedLeaf := [⟨⟨1796585981152795,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2501752189579448,[0, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨40812680119482788,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨26946575747712903,[0, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t19517 : CornerProof.Search := .done
def c19518 : Cut := ⟨19518,[(61310060517579817,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(10878787173485113,11218749272656522),(-6458161865649292,-5381801554707744),(3739583090885507,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f19518 : AnnotatedLeaf := [⟨⟨6440113593630497,[0, 9, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17777471104895172,[0, 9, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨29079877008149108,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18760132331253157,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t19518 : CornerProof.Search := .done
def c19524 : Cut := ⟨19524,[(63668139768255964,64847179393594037),(313035020527258482,318340698841279812),(7074237752028440,8842797190035550),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(10198862975142293,10878787173485113),(-11698482657919205,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f19524 : AnnotatedLeaf := [⟨⟨10906859226855221,[0, 9, 7, 3, 4]⟩,.terminal⟩,⟨⟨44225190174359357,[0, 9, 2, 7, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13575728106601619,[0, 6, 2, 7, 1, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨3349816530111737,[0, 7, 10, 1, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t19524 : CornerProof.Search := .done
def c19527 : Cut := ⟨19527,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f19527 : AnnotatedLeaf := [⟨⟨18361553118467082,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5922715575296315,[0, 9, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22698388630976503,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25074936713188033,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t19527 : CornerProof.Search := .done
def c19528 : Cut := ⟨19528,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19528 : AnnotatedLeaf := [⟨⟨5620367242975129,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨7270954088459361,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29427831053162340,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29738441653331104,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t19528 : CornerProof.Search := .done
def c19530 : Cut := ⟨19530,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f19530 : AnnotatedLeaf := [⟨⟨18361553118467082,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5922715575296315,[0, 9, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22698388630976503,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25074936713188033,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t19530 : CornerProof.Search := .done
def c19531 : Cut := ⟨19531,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19531 : AnnotatedLeaf := [⟨⟨17793044570184091,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨2099697257483069,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31279434951121547,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20885417259139227,[0, 9, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t19531 : CornerProof.Search := .done
def c19550 : Cut := ⟨19550,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13992684042240132,-12916323731298583),(-17678029156913310,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f19550 : AnnotatedLeaf := [⟨⟨17455703701103799,[4, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17390761362131552,[2, 7, 10, 1, 0, 4, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17698856431692452,[0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19512272543000130,[0, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t19550 : CornerProof.Search := .done
def c19580 : Cut := ⟨19580,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f19580 : AnnotatedLeaf := [⟨⟨22194207193927862,[6, 2, 10, 1, 4, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨18447745530151490,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨24438454507066807,[6, 2, 1, 11, 3, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨6977186806781775,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t19580 : CornerProof.Search := .done
def c19583 : Cut := ⟨19583,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f19583 : AnnotatedLeaf := [⟨⟨22194207193927862,[6, 2, 10, 1, 4, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨18447745530151490,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨24438454507066807,[6, 2, 1, 11, 3, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨6977186806781775,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t19583 : CornerProof.Search := .done
def c19594 : Cut := ⟨19594,[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f19594 : AnnotatedLeaf := [⟨⟨22727095367634897,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨24474146074545673,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8897270134831768,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15959082460915596,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t19594 : CornerProof.Search := .done
def c19597 : Cut := ⟨19597,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f19597 : AnnotatedLeaf := [⟨⟨11768893519760583,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨46269206799547063,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6550513472241685,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7468980246378603,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t19597 : CornerProof.Search := .done
def c19600 : Cut := ⟨19600,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f19600 : AnnotatedLeaf := [⟨⟨11768893519760583,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨46269206799547063,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6550513472241685,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7468980246378603,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t19600 : CornerProof.Search := .done
def cuts : List Cut := [c19465,c19499,c19502,c19510,c19511,c19517,c19518,c19524,c19527,c19528,c19530,c19531,c19550,c19580,c19583,c19594,c19597,c19600]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19465,t19465,c19465.box),(f19499,t19499,c19499.box),(f19502,t19502,c19502.box),(f19510,t19510,c19510.box),(f19511,t19511,c19511.box),(f19517,t19517,c19517.box),(f19518,t19518,c19518.box),(f19524,t19524,c19524.box),(f19527,t19527,c19527.box),(f19528,t19528,c19528.box),(f19530,t19530,c19530.box),(f19531,t19531,c19531.box),(f19550,t19550,c19550.box),(f19580,t19580,c19580.box),(f19583,t19583,c19583.box),(f19594,t19594,c19594.box),(f19597,t19597,c19597.box),(f19600,t19600,c19600.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19465 : FifthStrict.CornerKernel.rawCheck f19465 t19465 c19465.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19465 : StrictCut c19465 := physical c19465 f19465 t19465 check19465
theorem check19499 : FifthStrict.CornerKernel.rawCheck f19499 t19499 c19499.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19499 : StrictCut c19499 := physical c19499 f19499 t19499 check19499
theorem check19502 : FifthStrict.CornerKernel.rawCheck f19502 t19502 c19502.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19502 : StrictCut c19502 := physical c19502 f19502 t19502 check19502
theorem check19510 : FifthStrict.CornerKernel.rawCheck f19510 t19510 c19510.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19510 : StrictCut c19510 := physical c19510 f19510 t19510 check19510
theorem check19511 : FifthStrict.CornerKernel.rawCheck f19511 t19511 c19511.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19511 : StrictCut c19511 := physical c19511 f19511 t19511 check19511
theorem check19517 : FifthStrict.CornerKernel.rawCheck f19517 t19517 c19517.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19517 : StrictCut c19517 := physical c19517 f19517 t19517 check19517
theorem check19518 : FifthStrict.CornerKernel.rawCheck f19518 t19518 c19518.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19518 : StrictCut c19518 := physical c19518 f19518 t19518 check19518
theorem check19524 : FifthStrict.CornerKernel.rawCheck f19524 t19524 c19524.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19524 : StrictCut c19524 := physical c19524 f19524 t19524 check19524
theorem check19527 : FifthStrict.CornerKernel.rawCheck f19527 t19527 c19527.box = true := check_of_batch batchCheckOK 8 rfl
theorem area19527 : StrictCut c19527 := physical c19527 f19527 t19527 check19527
theorem check19528 : FifthStrict.CornerKernel.rawCheck f19528 t19528 c19528.box = true := check_of_batch batchCheckOK 9 rfl
theorem area19528 : StrictCut c19528 := physical c19528 f19528 t19528 check19528
theorem check19530 : FifthStrict.CornerKernel.rawCheck f19530 t19530 c19530.box = true := check_of_batch batchCheckOK 10 rfl
theorem area19530 : StrictCut c19530 := physical c19530 f19530 t19530 check19530
theorem check19531 : FifthStrict.CornerKernel.rawCheck f19531 t19531 c19531.box = true := check_of_batch batchCheckOK 11 rfl
theorem area19531 : StrictCut c19531 := physical c19531 f19531 t19531 check19531
theorem check19550 : FifthStrict.CornerKernel.rawCheck f19550 t19550 c19550.box = true := check_of_batch batchCheckOK 12 rfl
theorem area19550 : StrictCut c19550 := physical c19550 f19550 t19550 check19550
theorem check19580 : FifthStrict.CornerKernel.rawCheck f19580 t19580 c19580.box = true := check_of_batch batchCheckOK 13 rfl
theorem area19580 : StrictCut c19580 := physical c19580 f19580 t19580 check19580
theorem check19583 : FifthStrict.CornerKernel.rawCheck f19583 t19583 c19583.box = true := check_of_batch batchCheckOK 14 rfl
theorem area19583 : StrictCut c19583 := physical c19583 f19583 t19583 check19583
theorem check19594 : FifthStrict.CornerKernel.rawCheck f19594 t19594 c19594.box = true := check_of_batch batchCheckOK 15 rfl
theorem area19594 : StrictCut c19594 := physical c19594 f19594 t19594 check19594
theorem check19597 : FifthStrict.CornerKernel.rawCheck f19597 t19597 c19597.box = true := check_of_batch batchCheckOK 16 rfl
theorem area19597 : StrictCut c19597 := physical c19597 f19597 t19597 check19597
theorem check19600 : FifthStrict.CornerKernel.rawCheck f19600 t19600 c19600.box = true := check_of_batch batchCheckOK 17 rfl
theorem area19600 : StrictCut c19600 := physical c19600 f19600 t19600 check19600
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19465
  · exact area19499
  · exact area19502
  · exact area19510
  · exact area19511
  · exact area19517
  · exact area19518
  · exact area19524
  · exact area19527
  · exact area19528
  · exact area19530
  · exact area19531
  · exact area19550
  · exact area19580
  · exact area19583
  · exact area19594
  · exact area19597
  · exact area19600
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0505
