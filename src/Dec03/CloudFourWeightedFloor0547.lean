import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0547
def c29697 : Cut := ⟨29697,[(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(3399620991714097,3739583090885507),(-6458161865649292,-5381801554707744),(-1699810495857050,-1359848396685640),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]⟩
def f29697 : AnnotatedLeaf := [⟨⟨29531050572729266,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10784910745360372,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4491195268353641,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨27250437451484655,[0, 9, 6, 2, 10, 1, 11, 3, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t29697 : CornerProof.Search := .done
def c29699 : Cut := ⟨29699,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,10611356628042660),(2719696793371278,4079545190056917),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29699 : AnnotatedLeaf := [⟨⟨146203345239684,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29488924465237976,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20335770743180156,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨22086695484270118,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t29699 : CornerProof.Search := .done
def c29722 : Cut := ⟨29722,[(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def f29722 : AnnotatedLeaf := [⟨⟨27699885912907562,[0, 9, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8890770395734358,[0, 9, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25078611794599155,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨10388325934686858,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩]
def t29722 : CornerProof.Search := .done
def c29726 : Cut := ⟨29726,[(58951981266903670,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29726 : AnnotatedLeaf := [⟨⟨7960563782203999,[2, 10, 1, 5, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨30099656860640824,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5323478354266225,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28673895040816886,[0, 9, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t29726 : CornerProof.Search := .done
def c29727 : Cut := ⟨29727,[(60131020892241743,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,14278408165199210),(-5919981710178518,-5381801554707744),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(1359848396685639,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f29727 : AnnotatedLeaf := [⟨⟨3871111505500309,[7, 10, 11, 4, 0, 2]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨10143022223001601,[0, 9, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19507539243270506,[0, 7, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨38535921066155518,[0, 9, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29727 : CornerProof.Search := .done
def c29730 : Cut := ⟨29730,[(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(5439393586742556,5779355685913965),(-4305441243766195,-4036351166030808),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]⟩
def f29730 : AnnotatedLeaf := [⟨⟨23914440298123137,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1027462459972974,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18475684853433380,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨28640006426398442,[0, 6, 2, 10, 1, 11, 3, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩]
def t29730 : CornerProof.Search := .done
def c29732 : Cut := ⟨29732,[(61310060517579817,62489100142917890),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(1359848396685639,4079545190056917),(-2152720621883098,0)]⟩
def f29732 : AnnotatedLeaf := [⟨⟨21335114241288648,[0, 6, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19565015262636395,[0, 6, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨29355089806027270,[7, 1, 3, 5, 0, 9, 2]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1802374727975621,[7, 10, 1, 3, 5, 12, 0, 2]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t29732 : CornerProof.Search := .done
def c29751 : Cut := ⟨29751,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,14148475504056880),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f29751 : AnnotatedLeaf := [⟨⟨36793140634639837,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4222817993052490,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19062802942957816,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11978832467277790,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩]
def t29751 : CornerProof.Search := .done
def c29761 : Cut := ⟨29761,[(56593902016227524,61310060517579817),(318340698841279812,325414936593308252),(0,7074237752028440),(14278408165199210,14958332363542030),(-6458161865649292,-4305441243766195),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29761 : AnnotatedLeaf := [⟨⟨27676970589197185,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5233538299173499,[0, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3093077484282421,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36054007665274829,[0, 9, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t29761 : CornerProof.Search := .done
def c29764 : Cut := ⟨29764,[(58951981266903670,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6996342021120067,-6458161865649292),(3399620991714097,4079545190056917),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f29764 : AnnotatedLeaf := [⟨⟨13733336295333859,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19623850556833724,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13363541622647608,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25336865563112743,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29764 : CornerProof.Search := .done
def c29781 : Cut := ⟨29781,[(63668139768255964,64847179393594037),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(18357953355256127,19037877553598947),(-6458161865649292,-4771809521594709),(10878787173485113,12238635570170752),(-11824213792028165,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f29781 : AnnotatedLeaf := [⟨⟨29013620223626298,[2, 10, 3, 4, 0]⟩,.terminal⟩,⟨⟨7122761233194493,[0, 2, 3, 11, 5, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨2728606354586097,[0, 9, 2, 3, 5]⟩,.terminal⟩,⟨⟨33192606226521046,[0, 9, 6, 7, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t29781 : CornerProof.Search := .done
def c29791 : Cut := ⟨29791,[(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29791 : AnnotatedLeaf := [⟨⟨3880828324070024,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14210695806211356,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17233357672851192,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36732712234795361,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29791 : CornerProof.Search := .done
def c29809 : Cut := ⟨29809,[(70742377520284405,75458536021636699),(318340698841279812,321877817717294032),(7074237752028440,10611356628042660),(16318180760227669,20397725950284586),(-9687242798473938,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f29809 : AnnotatedLeaf := [⟨⟨13563189869066238,[2, 7, 8, 1, 11, 5, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2188657905757632,[2, 7, 1, 11, 5, 12, 0, 9]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨17625864466832634,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨38679881796271429,[2, 7, 10, 3, 5, 12, 0, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t29809 : CornerProof.Search := .done
def c29827 : Cut := ⟨29827,[(61310060517579817,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-5381801554707744,-4843621399236970),(0,679924198342819),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f29827 : AnnotatedLeaf := [⟨⟨38006486031985156,[0, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9292642217689892,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨17533308271197459,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7225157517055428,[2, 7, 10, 1, 8, 5, 12, 0, 9]⟩,(.rotate 4 .terminal)⟩]
def t29827 : CornerProof.Search := .done
def c29831 : Cut := ⟨29831,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-2152720621883098,0)]⟩
def f29831 : AnnotatedLeaf := [⟨⟨6735007141943,[0, 6, 2, 7, 10, 11, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨38334238667378870,[0, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11744284698475126,[0, 6, 2, 7, 3, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21972335664931995,[0, 2, 7, 3, 4]⟩,.terminal⟩]
def t29831 : CornerProof.Search := .done
def c29837 : Cut := ⟨29837,[(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-5919981710178518,-5381801554707744),(2719696793371278,3399620991714097),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f29837 : AnnotatedLeaf := [⟨⟨12930699424551231,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8997100950400227,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29105270032205087,[0, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21024523630771389,[0, 9, 2, 7, 1, 3, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t29837 : CornerProof.Search := .done
def c29846 : Cut := ⟨29846,[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(-2152720621883098,0)]⟩
def f29846 : AnnotatedLeaf := [⟨⟨12990226360031851,[2, 7, 10, 1, 11, 5, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨30413524464060102,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨246370750680792,[2, 10, 1, 11, 5, 0, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨28407472463155189,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t29846 : CornerProof.Search := .done
def c29848 : Cut := ⟨29848,[(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-5445718081771265),(4079545190056917,5439393586742556),(-1076360310941549,0)]⟩
def f29848 : AnnotatedLeaf := [⟨⟨17624590578252228,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23634307417735745,[0, 6, 2, 1, 3, 11, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨10926278543201939,[0, 9, 2, 7, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨19872417498738022,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t29848 : CornerProof.Search := .done
def cuts : List Cut := [c29697,c29699,c29722,c29726,c29727,c29730,c29732,c29751,c29761,c29764,c29781,c29791,c29809,c29827,c29831,c29837,c29846,c29848]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29697,t29697,c29697.box),(f29699,t29699,c29699.box),(f29722,t29722,c29722.box),(f29726,t29726,c29726.box),(f29727,t29727,c29727.box),(f29730,t29730,c29730.box),(f29732,t29732,c29732.box),(f29751,t29751,c29751.box),(f29761,t29761,c29761.box),(f29764,t29764,c29764.box),(f29781,t29781,c29781.box),(f29791,t29791,c29791.box),(f29809,t29809,c29809.box),(f29827,t29827,c29827.box),(f29831,t29831,c29831.box),(f29837,t29837,c29837.box),(f29846,t29846,c29846.box),(f29848,t29848,c29848.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29697 : FifthStrict.CornerKernel.rawCheck f29697 t29697 c29697.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29697 : StrictCut c29697 := physical c29697 f29697 t29697 check29697
theorem check29699 : FifthStrict.CornerKernel.rawCheck f29699 t29699 c29699.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29699 : StrictCut c29699 := physical c29699 f29699 t29699 check29699
theorem check29722 : FifthStrict.CornerKernel.rawCheck f29722 t29722 c29722.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29722 : StrictCut c29722 := physical c29722 f29722 t29722 check29722
theorem check29726 : FifthStrict.CornerKernel.rawCheck f29726 t29726 c29726.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29726 : StrictCut c29726 := physical c29726 f29726 t29726 check29726
theorem check29727 : FifthStrict.CornerKernel.rawCheck f29727 t29727 c29727.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29727 : StrictCut c29727 := physical c29727 f29727 t29727 check29727
theorem check29730 : FifthStrict.CornerKernel.rawCheck f29730 t29730 c29730.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29730 : StrictCut c29730 := physical c29730 f29730 t29730 check29730
theorem check29732 : FifthStrict.CornerKernel.rawCheck f29732 t29732 c29732.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29732 : StrictCut c29732 := physical c29732 f29732 t29732 check29732
theorem check29751 : FifthStrict.CornerKernel.rawCheck f29751 t29751 c29751.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29751 : StrictCut c29751 := physical c29751 f29751 t29751 check29751
theorem check29761 : FifthStrict.CornerKernel.rawCheck f29761 t29761 c29761.box = true := check_of_batch batchCheckOK 8 rfl
theorem area29761 : StrictCut c29761 := physical c29761 f29761 t29761 check29761
theorem check29764 : FifthStrict.CornerKernel.rawCheck f29764 t29764 c29764.box = true := check_of_batch batchCheckOK 9 rfl
theorem area29764 : StrictCut c29764 := physical c29764 f29764 t29764 check29764
theorem check29781 : FifthStrict.CornerKernel.rawCheck f29781 t29781 c29781.box = true := check_of_batch batchCheckOK 10 rfl
theorem area29781 : StrictCut c29781 := physical c29781 f29781 t29781 check29781
theorem check29791 : FifthStrict.CornerKernel.rawCheck f29791 t29791 c29791.box = true := check_of_batch batchCheckOK 11 rfl
theorem area29791 : StrictCut c29791 := physical c29791 f29791 t29791 check29791
theorem check29809 : FifthStrict.CornerKernel.rawCheck f29809 t29809 c29809.box = true := check_of_batch batchCheckOK 12 rfl
theorem area29809 : StrictCut c29809 := physical c29809 f29809 t29809 check29809
theorem check29827 : FifthStrict.CornerKernel.rawCheck f29827 t29827 c29827.box = true := check_of_batch batchCheckOK 13 rfl
theorem area29827 : StrictCut c29827 := physical c29827 f29827 t29827 check29827
theorem check29831 : FifthStrict.CornerKernel.rawCheck f29831 t29831 c29831.box = true := check_of_batch batchCheckOK 14 rfl
theorem area29831 : StrictCut c29831 := physical c29831 f29831 t29831 check29831
theorem check29837 : FifthStrict.CornerKernel.rawCheck f29837 t29837 c29837.box = true := check_of_batch batchCheckOK 15 rfl
theorem area29837 : StrictCut c29837 := physical c29837 f29837 t29837 check29837
theorem check29846 : FifthStrict.CornerKernel.rawCheck f29846 t29846 c29846.box = true := check_of_batch batchCheckOK 16 rfl
theorem area29846 : StrictCut c29846 := physical c29846 f29846 t29846 check29846
theorem check29848 : FifthStrict.CornerKernel.rawCheck f29848 t29848 c29848.box = true := check_of_batch batchCheckOK 17 rfl
theorem area29848 : StrictCut c29848 := physical c29848 f29848 t29848 check29848
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29697
  · exact area29699
  · exact area29722
  · exact area29726
  · exact area29727
  · exact area29730
  · exact area29732
  · exact area29751
  · exact area29761
  · exact area29764
  · exact area29781
  · exact area29791
  · exact area29809
  · exact area29827
  · exact area29831
  · exact area29837
  · exact area29846
  · exact area29848
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0547
