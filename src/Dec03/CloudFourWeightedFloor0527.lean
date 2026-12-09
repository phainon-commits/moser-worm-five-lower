import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0527
def c26789 : Cut := ⟨26789,[(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-2152720621883098,0)]⟩
def f26789 : AnnotatedLeaf := [⟨⟨7170798932663035,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18368705915539257,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13948534282315498,[0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32569554907410143,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26789 : CornerProof.Search := .done
def c26791 : Cut := ⟨26791,[(66026219018932111,68384298269608258),(338236992518859799,338679132378361577),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6054526749046212,-5919981710178518),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f26791 : AnnotatedLeaf := [⟨⟨7170798932663035,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18368705915539257,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13948534282315498,[0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32569554907410143,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26791 : CornerProof.Search := .done
def c26792 : Cut := ⟨26792,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(0,10611356628042660),(2719696793371278,3399620991714097),(-6996342021120067,-6458161865649292),(-2039772595028460,-1359848396685640),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-4305441243766195,0)]⟩
def f26792 : AnnotatedLeaf := [⟨⟨2044337353538768,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3870591389915432,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨37655041368030307,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28487623926443427,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t26792 : CornerProof.Search := .done
def c26804 : Cut := ⟨26804,[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f26804 : AnnotatedLeaf := [⟨⟨242120217323683,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21276530243079194,[0, 6, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27449061786742444,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨23089881790782614,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t26804 : CornerProof.Search := .done
def c26805 : Cut := ⟨26805,[(57772941641565597,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(6799241983428195,8159090380113834),(-3767261088295421,-3229080932824647),(0,5439393586742556),(-8385464716103539,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f26805 : AnnotatedLeaf := [⟨⟨242120217323683,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21276530243079194,[0, 6, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27449061786742444,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨23089881790782614,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t26805 : CornerProof.Search := .done
def c26814 : Cut := ⟨26814,[(60131020892241743,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6458161865649292,-5919981710178518),(6799241983428195,9518938776799473),(-11301783264886261,-10763603109415486),(1359848396685639,4079545190056917),(-4225241862177921,0)]⟩
def f26814 : AnnotatedLeaf := [⟨⟨43152283367727264,[0, 9, 7, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19631845491007420,[0, 7, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3742718704111665,[0, 7, 10, 3, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5530746475081584,[7, 10, 11, 4, 0, 2]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩]
def t26814 : CornerProof.Search := .done
def c26849 : Cut := ⟨26849,[(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-15675826220480323,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f26849 : AnnotatedLeaf := [⟨⟨17201866397384524,[0, 6, 7, 3, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24680795988580985,[0, 9, 6, 7, 3, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17504171350731795,[0, 2, 8, 3, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12670760301230630,[0, 6, 7, 10, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t26849 : CornerProof.Search := .done
def c26878 : Cut := ⟨26878,[(63668139768255964,66026219018932111),(311266461089251372,312150740808254927),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2379734694199868,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f26878 : AnnotatedLeaf := [⟨⟨9494186092527520,[0, 9, 2, 1, 3, 11, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10239090045748290,[0, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨33633190783993316,[0, 9, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18691127115658808,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t26878 : CornerProof.Search := .done
def c26901 : Cut := ⟨26901,[(56593902016227524,61310060517579817),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6031323663334043,-4305441243766195),(1359848396685639,2719696793371278),(-7534522176590841,-7265432098855454),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26901 : AnnotatedLeaf := [⟨⟨25400119088253523,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3539574943806255,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27218378190456490,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15899521815411666,[0, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t26901 : CornerProof.Search := .done
def c26924 : Cut := ⟨26924,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f26924 : AnnotatedLeaf := [⟨⟨39813257134279073,[0, 6, 2, 10, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16643425664641358,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3235221965983712,[2, 7, 10, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12365689273023791,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩]
def t26924 : CornerProof.Search := .done
def c26931 : Cut := ⟨26931,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(1359848396685639,2039772595028458),(-6458161865649292,-5919981710178518),(0,4079545190056917),(-2152720621883098,0)]⟩
def f26931 : AnnotatedLeaf := [⟨⟨2341138838727242,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37305971073156087,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2169369747327712,[2, 7, 10, 1, 3, 4, 5, 0, 9, 6]⟩,(.cut 2 7 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨30241114378716893,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t26931 : CornerProof.Search := .done
def c26946 : Cut := ⟨26946,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8431734338387173,-6458161865649292),(10878787173485113,16318180760227669),(-8610882487532389,-5563231767856139),(5439393586742556,8159090380113834),(-2152720621883098,0)]⟩
def f26946 : AnnotatedLeaf := [⟨⟨33961902285746310,[0, 2, 7, 10, 11, 5]⟩,.terminal⟩,⟨⟨27962011652141195,[0, 6, 2, 7, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨1631589438908474,[0, 6, 2, 3, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8502090661131955,[2, 3, 5, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩]
def t26946 : CornerProof.Search := .done
def c26947 : Cut := ⟨26947,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-13598483966856393,-2719696793371279),(-8610882487532389,0),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f26947 : AnnotatedLeaf := [⟨⟨16206646973550168,[0, 2, 7, 12, 1, 9, 5]⟩,.terminal⟩,⟨⟨14354230267782630,[0, 6, 2, 12, 1, 9, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27430728433891021,[0, 6, 2, 7, 12, 1, 9, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14065988362704114,[0, 6, 2, 7, 12, 1, 9, 3, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t26947 : CornerProof.Search := .done
def c26988 : Cut := ⟨26988,[(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-13598483966856393),(-8610882487532389,-1430764058002051),(-10878787173485114,0),(0,4305441243766194)]⟩
def f26988 : AnnotatedLeaf := [⟨⟨23051508311711250,[4, 6, 2, 7, 1, 3, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3000291370397978,[4, 6, 2, 7, 1, 9, 3, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨44094100477269767,[4, 0, 6, 2, 7, 1, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1911693878548939,[4, 6, 2, 12, 1, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩]
def t26988 : CornerProof.Search := .done
def c27026 : Cut := ⟨27026,[(63668139768255964,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,8842797190035550),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f27026 : AnnotatedLeaf := [⟨⟨7518846904180170,[4, 0, 9, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨30139852646125555,[4, 0, 9, 6, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21151414243499122,[6, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13247480244123088,[2, 1, 11, 8, 4, 9]⟩,.terminal⟩]
def t27026 : CornerProof.Search := .done
def c27039 : Cut := ⟨27039,[(70742377520284405,73100456770960552),(342216251254375798,343100530973379353),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-7534522176590841,-6458161865649292),(-18357953355256130,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-197082563725315)]⟩
def f27039 : AnnotatedLeaf := [⟨⟨25430685199068471,[9, 6, 2, 10, 1, 3, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22911129958404607,[9, 6, 2, 10, 1, 12, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19124273744159295,[9, 6, 2, 1, 3, 12, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4591505136295561,[9, 6, 2, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t27039 : CornerProof.Search := .done
def c27043 : Cut := ⟨27043,[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f27043 : AnnotatedLeaf := [⟨⟨26808814859563112,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34227062308340966,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6024819889011367,[4, 9, 6, 2, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4996896981012489,[4, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t27043 : CornerProof.Search := .done
def c27044 : Cut := ⟨27044,[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,14148475504056880),(-19037877553598949,-18357953355256130),(-7534522176590841,-6996342021120067),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f27044 : AnnotatedLeaf := [⟨⟨5943188578914372,[4, 0, 6, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5094283395815501,[6, 2, 10, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨47414629846803135,[4, 0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13605492216394926,[4, 9, 6, 2, 1, 8, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t27044 : CornerProof.Search := .done
def cuts : List Cut := [c26789,c26791,c26792,c26804,c26805,c26814,c26849,c26878,c26901,c26924,c26931,c26946,c26947,c26988,c27026,c27039,c27043,c27044]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26789,t26789,c26789.box),(f26791,t26791,c26791.box),(f26792,t26792,c26792.box),(f26804,t26804,c26804.box),(f26805,t26805,c26805.box),(f26814,t26814,c26814.box),(f26849,t26849,c26849.box),(f26878,t26878,c26878.box),(f26901,t26901,c26901.box),(f26924,t26924,c26924.box),(f26931,t26931,c26931.box),(f26946,t26946,c26946.box),(f26947,t26947,c26947.box),(f26988,t26988,c26988.box),(f27026,t27026,c27026.box),(f27039,t27039,c27039.box),(f27043,t27043,c27043.box),(f27044,t27044,c27044.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26789 : FifthStrict.CornerKernel.rawCheck f26789 t26789 c26789.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26789 : StrictCut c26789 := physical c26789 f26789 t26789 check26789
theorem check26791 : FifthStrict.CornerKernel.rawCheck f26791 t26791 c26791.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26791 : StrictCut c26791 := physical c26791 f26791 t26791 check26791
theorem check26792 : FifthStrict.CornerKernel.rawCheck f26792 t26792 c26792.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26792 : StrictCut c26792 := physical c26792 f26792 t26792 check26792
theorem check26804 : FifthStrict.CornerKernel.rawCheck f26804 t26804 c26804.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26804 : StrictCut c26804 := physical c26804 f26804 t26804 check26804
theorem check26805 : FifthStrict.CornerKernel.rawCheck f26805 t26805 c26805.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26805 : StrictCut c26805 := physical c26805 f26805 t26805 check26805
theorem check26814 : FifthStrict.CornerKernel.rawCheck f26814 t26814 c26814.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26814 : StrictCut c26814 := physical c26814 f26814 t26814 check26814
theorem check26849 : FifthStrict.CornerKernel.rawCheck f26849 t26849 c26849.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26849 : StrictCut c26849 := physical c26849 f26849 t26849 check26849
theorem check26878 : FifthStrict.CornerKernel.rawCheck f26878 t26878 c26878.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26878 : StrictCut c26878 := physical c26878 f26878 t26878 check26878
theorem check26901 : FifthStrict.CornerKernel.rawCheck f26901 t26901 c26901.box = true := check_of_batch batchCheckOK 8 rfl
theorem area26901 : StrictCut c26901 := physical c26901 f26901 t26901 check26901
theorem check26924 : FifthStrict.CornerKernel.rawCheck f26924 t26924 c26924.box = true := check_of_batch batchCheckOK 9 rfl
theorem area26924 : StrictCut c26924 := physical c26924 f26924 t26924 check26924
theorem check26931 : FifthStrict.CornerKernel.rawCheck f26931 t26931 c26931.box = true := check_of_batch batchCheckOK 10 rfl
theorem area26931 : StrictCut c26931 := physical c26931 f26931 t26931 check26931
theorem check26946 : FifthStrict.CornerKernel.rawCheck f26946 t26946 c26946.box = true := check_of_batch batchCheckOK 11 rfl
theorem area26946 : StrictCut c26946 := physical c26946 f26946 t26946 check26946
theorem check26947 : FifthStrict.CornerKernel.rawCheck f26947 t26947 c26947.box = true := check_of_batch batchCheckOK 12 rfl
theorem area26947 : StrictCut c26947 := physical c26947 f26947 t26947 check26947
theorem check26988 : FifthStrict.CornerKernel.rawCheck f26988 t26988 c26988.box = true := check_of_batch batchCheckOK 13 rfl
theorem area26988 : StrictCut c26988 := physical c26988 f26988 t26988 check26988
theorem check27026 : FifthStrict.CornerKernel.rawCheck f27026 t27026 c27026.box = true := check_of_batch batchCheckOK 14 rfl
theorem area27026 : StrictCut c27026 := physical c27026 f27026 t27026 check27026
theorem check27039 : FifthStrict.CornerKernel.rawCheck f27039 t27039 c27039.box = true := check_of_batch batchCheckOK 15 rfl
theorem area27039 : StrictCut c27039 := physical c27039 f27039 t27039 check27039
theorem check27043 : FifthStrict.CornerKernel.rawCheck f27043 t27043 c27043.box = true := check_of_batch batchCheckOK 16 rfl
theorem area27043 : StrictCut c27043 := physical c27043 f27043 t27043 check27043
theorem check27044 : FifthStrict.CornerKernel.rawCheck f27044 t27044 c27044.box = true := check_of_batch batchCheckOK 17 rfl
theorem area27044 : StrictCut c27044 := physical c27044 f27044 t27044 check27044
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26789
  · exact area26791
  · exact area26792
  · exact area26804
  · exact area26805
  · exact area26814
  · exact area26849
  · exact area26878
  · exact area26901
  · exact area26924
  · exact area26931
  · exact area26946
  · exact area26947
  · exact area26988
  · exact area27026
  · exact area27039
  · exact area27043
  · exact area27044
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0527
