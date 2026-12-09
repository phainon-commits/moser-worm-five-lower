import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0651
def c19466 : Cut := ⟨19466,[(63668139768255964,64847179393594037),(313919300246262037,314803579965265592),(5305678314021330,7074237752028440),(17678029156913308,18017991256084717),(-6458161865649292,-5919981710178518),(9178976677628063,9518938776799473),(-10763603109415486,-10225422953944712),(2719696793371278,4759469388399736),(-2152720621883098,-1076360310941549)]⟩
def f19466 : AnnotatedLeaf := [⟨⟨5659045669784461,[0, 9, 2, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨29824261671369524,[0, 9, 6, 2, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5057095624454031,[0, 9, 7, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨16006026974624989,[0, 9, 6, 7, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨15511164097694927,[0, 2, 10, 3, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t19466 : CornerProof.Search := .done
def c19468 : Cut := ⟨19468,[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11301783264886261,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f19468 : AnnotatedLeaf := [⟨⟨3534659178275647,[0, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨19874254823272639,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19570392056193694,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14063160850843215,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15015127129342739,[0, 9, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19468 : CornerProof.Search := .done
def c19486 : Cut := ⟨19486,[(66026219018932111,68384298269608258),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-8610882487532389,-4305441243766195),(9518938776799473,10198862975142293),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f19486 : AnnotatedLeaf := [⟨⟨20774610601075199,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13093443662250968,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30508372835777537,[0, 9, 6, 7, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1481531585881595,[0, 9, 6, 2, 3, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨6199635352942634,[0, 9, 6, 2, 10, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t19486 : CornerProof.Search := .done
def c19504 : Cut := ⟨19504,[(56593902016227524,61310060517579817),(339563412097365133,367860363105478894),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-10878787173485114),(-12916323731298583,-5302943164944515),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f19504 : AnnotatedLeaf := [⟨⟨9623146415655695,[2, 10, 1, 8, 4, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14518744182451319,[0, 9, 2, 7, 10, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4031671817931578,[4, 0, 9, 2, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15685786381416215,[2, 10, 1, 4, 0, 9, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28198245240473127,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t19504 : CornerProof.Search := .done
def c19520 : Cut := ⟨19520,[(61310060517579817,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(10878787173485113,11218749272656522),(-6458161865649292,-5381801554707744),(3739583090885507,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f19520 : AnnotatedLeaf := [⟨⟨6988828359616948,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3511335716817980,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31151930479623314,[0, 9, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15409132706265043,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14996366775604649,[0, 9, 2, 1, 3, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩]
def t19520 : CornerProof.Search := .done
def c19559 : Cut := ⟨19559,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-17678029156913310,-17338067057741901),(-7534522176590841,-6996342021120067),(-17338067057741901,-16998104958570491),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-334903520961958)]⟩
def f19559 : AnnotatedLeaf := [⟨⟨32502386709358065,[9, 6, 2, 7, 10, 1, 12, 4]⟩,.terminal⟩,⟨⟨12624437008710198,[9, 6, 2, 1, 3, 12, 4]⟩,.terminal⟩,⟨⟨18462634358461983,[2, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨348958498794244,[9, 6, 2, 1, 8, 12, 4]⟩,.terminal⟩,⟨⟨8119177462603444,[2, 7, 1, 4, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t19559 : CornerProof.Search := .done
def c19581 : Cut := ⟨19581,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-16998104958570491,-16318180760227671),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,-898481816603281)]⟩
def f19581 : AnnotatedLeaf := [⟨⟨12437737728112965,[6, 2, 1, 11, 12, 0, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3232252836056601,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13577662780943944,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31663885634031955,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11146055058782469,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t19581 : CornerProof.Search := .done
def c19593 : Cut := ⟨19593,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(3537118876014220,10611356628042660),(-17678029156913310,-16998104958570491),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-5439393586742557,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f19593 : AnnotatedLeaf := [⟨⟨18376964850360544,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22755344659930994,[4, 0, 9, 6, 2, 7, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨131209672852453,[4, 0, 6, 2, 10, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨15721718965825419,[0, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15072355888958524,[4, 0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩]
def t19593 : CornerProof.Search := .done
def c19595 : Cut := ⟨19595,[(70742377520284405,71921417145622478),(347521929568397128,348406209287400683),(3537118876014220,10611356628042660),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-15707081201894275,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-1325106007864237)]⟩
def f19595 : AnnotatedLeaf := [⟨⟨18663145062223653,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2399309923246606,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨13345042492703033,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨17915199846188918,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨19734896713565724,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t19595 : CornerProof.Search := .done
def c19609 : Cut := ⟨19609,[(72510936958291515,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-8610882487532389,-7534522176590841),(-13598483966856393,-12918559768513574),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-17819122429639)]⟩
def f19609 : AnnotatedLeaf := [⟨⟨2017666243911946,[0, 9, 6, 2, 7, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6345379481188947,[0, 6, 2, 7, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨4326840763928389,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11710844498464381,[4, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨47656863050434270,[2, 7, 10, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t19609 : CornerProof.Search := .done
def c19614 : Cut := ⟨19614,[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,10611356628042660),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f19614 : AnnotatedLeaf := [⟨⟨17994854904711829,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16020636219470615,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18333363395045911,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨397479704718781,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19311259813980798,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19614 : CornerProof.Search := .done
def c19615 : Cut := ⟨19615,[(73100456770960552,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,14148475504056880),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f19615 : AnnotatedLeaf := [⟨⟨17994854904711829,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16020636219470615,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18333363395045911,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨397479704718781,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19311259813980798,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19615 : CornerProof.Search := .done
def c19627 : Cut := ⟨19627,[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(0,10611356628042660),(-13598483966856393,-12918559768513574),(-8610882487532389,-7534522176590841),(-14278408165199213,-13598483966856393),(-10763603109415486,-9687242798473938),(-5439393586742557,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f19627 : AnnotatedLeaf := [⟨⟨3864550870000276,[0, 6, 2, 10, 1, 11, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37399015871155732,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2745771767776853,[0, 6, 2, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24092785845693172,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3955469683301900,[0, 6, 2, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t19627 : CornerProof.Search := .done
def c19669 : Cut := ⟨19669,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f19669 : AnnotatedLeaf := [⟨⟨8606048720009136,[2, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18489338542524469,[4, 0, 9, 6, 2, 1, 8]⟩,(.rotate 4 .terminal)⟩,⟨⟨15994868856188216,[6, 2, 7, 1, 8, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22304362646739959,[6, 2, 7, 1, 3, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6662975272466153,[6, 2, 7, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t19669 : CornerProof.Search := .done
def c19685 : Cut := ⟨19685,[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(-8072702332061615,-7534522176590841),(-16318180760227671,-15638256561884852),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f19685 : AnnotatedLeaf := [⟨⟨13042290277567263,[4, 0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨19422360878599455,[4, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9594010792197587,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨21656795748870285,[4, 0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8342136340693344,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t19685 : CornerProof.Search := .done
def c19687 : Cut := ⟨19687,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-12238635570170754,-11898673470999344),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-3229080932824647,-1076360310941549)]⟩
def f19687 : AnnotatedLeaf := [⟨⟨243673851108735,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨41615207985439852,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5306211120949323,[2, 7, 1, 12, 0, 9, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨12374891184263312,[2, 7, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12517609896166713,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19687 : CornerProof.Search := .done
def c19688 : Cut := ⟨19688,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f19688 : AnnotatedLeaf := [⟨⟨243673851108735,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨41615207985439852,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5306211120949323,[2, 7, 1, 12, 0, 9, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨12374891184263312,[2, 7, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12517609896166713,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19688 : CornerProof.Search := .done
def c19689 : Cut := ⟨19689,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f19689 : AnnotatedLeaf := [⟨⟨3881079588900434,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5542373328167574,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22480289821431680,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25021662876591130,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15132188422837115,[6, 2, 7, 10, 1, 11, 3, 8, 12, 0]⟩,.terminal⟩]
def t19689 : CornerProof.Search := .done
def cuts : List Cut := [c19466,c19468,c19486,c19504,c19520,c19559,c19581,c19593,c19595,c19609,c19614,c19615,c19627,c19669,c19685,c19687,c19688,c19689]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19466,t19466,c19466.box),(f19468,t19468,c19468.box),(f19486,t19486,c19486.box),(f19504,t19504,c19504.box),(f19520,t19520,c19520.box),(f19559,t19559,c19559.box),(f19581,t19581,c19581.box),(f19593,t19593,c19593.box),(f19595,t19595,c19595.box),(f19609,t19609,c19609.box),(f19614,t19614,c19614.box),(f19615,t19615,c19615.box),(f19627,t19627,c19627.box),(f19669,t19669,c19669.box),(f19685,t19685,c19685.box),(f19687,t19687,c19687.box),(f19688,t19688,c19688.box),(f19689,t19689,c19689.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19466 : FifthStrict.CornerKernel.rawCheck f19466 t19466 c19466.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19466 : StrictCut c19466 := physical c19466 f19466 t19466 check19466
theorem check19468 : FifthStrict.CornerKernel.rawCheck f19468 t19468 c19468.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19468 : StrictCut c19468 := physical c19468 f19468 t19468 check19468
theorem check19486 : FifthStrict.CornerKernel.rawCheck f19486 t19486 c19486.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19486 : StrictCut c19486 := physical c19486 f19486 t19486 check19486
theorem check19504 : FifthStrict.CornerKernel.rawCheck f19504 t19504 c19504.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19504 : StrictCut c19504 := physical c19504 f19504 t19504 check19504
theorem check19520 : FifthStrict.CornerKernel.rawCheck f19520 t19520 c19520.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19520 : StrictCut c19520 := physical c19520 f19520 t19520 check19520
theorem check19559 : FifthStrict.CornerKernel.rawCheck f19559 t19559 c19559.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19559 : StrictCut c19559 := physical c19559 f19559 t19559 check19559
theorem check19581 : FifthStrict.CornerKernel.rawCheck f19581 t19581 c19581.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19581 : StrictCut c19581 := physical c19581 f19581 t19581 check19581
theorem check19593 : FifthStrict.CornerKernel.rawCheck f19593 t19593 c19593.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19593 : StrictCut c19593 := physical c19593 f19593 t19593 check19593
theorem check19595 : FifthStrict.CornerKernel.rawCheck f19595 t19595 c19595.box = true := check_of_batch batchCheckOK 8 rfl
theorem area19595 : StrictCut c19595 := physical c19595 f19595 t19595 check19595
theorem check19609 : FifthStrict.CornerKernel.rawCheck f19609 t19609 c19609.box = true := check_of_batch batchCheckOK 9 rfl
theorem area19609 : StrictCut c19609 := physical c19609 f19609 t19609 check19609
theorem check19614 : FifthStrict.CornerKernel.rawCheck f19614 t19614 c19614.box = true := check_of_batch batchCheckOK 10 rfl
theorem area19614 : StrictCut c19614 := physical c19614 f19614 t19614 check19614
theorem check19615 : FifthStrict.CornerKernel.rawCheck f19615 t19615 c19615.box = true := check_of_batch batchCheckOK 11 rfl
theorem area19615 : StrictCut c19615 := physical c19615 f19615 t19615 check19615
theorem check19627 : FifthStrict.CornerKernel.rawCheck f19627 t19627 c19627.box = true := check_of_batch batchCheckOK 12 rfl
theorem area19627 : StrictCut c19627 := physical c19627 f19627 t19627 check19627
theorem check19669 : FifthStrict.CornerKernel.rawCheck f19669 t19669 c19669.box = true := check_of_batch batchCheckOK 13 rfl
theorem area19669 : StrictCut c19669 := physical c19669 f19669 t19669 check19669
theorem check19685 : FifthStrict.CornerKernel.rawCheck f19685 t19685 c19685.box = true := check_of_batch batchCheckOK 14 rfl
theorem area19685 : StrictCut c19685 := physical c19685 f19685 t19685 check19685
theorem check19687 : FifthStrict.CornerKernel.rawCheck f19687 t19687 c19687.box = true := check_of_batch batchCheckOK 15 rfl
theorem area19687 : StrictCut c19687 := physical c19687 f19687 t19687 check19687
theorem check19688 : FifthStrict.CornerKernel.rawCheck f19688 t19688 c19688.box = true := check_of_batch batchCheckOK 16 rfl
theorem area19688 : StrictCut c19688 := physical c19688 f19688 t19688 check19688
theorem check19689 : FifthStrict.CornerKernel.rawCheck f19689 t19689 c19689.box = true := check_of_batch batchCheckOK 17 rfl
theorem area19689 : StrictCut c19689 := physical c19689 f19689 t19689 check19689
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19466
  · exact area19468
  · exact area19486
  · exact area19504
  · exact area19520
  · exact area19559
  · exact area19581
  · exact area19593
  · exact area19595
  · exact area19609
  · exact area19614
  · exact area19615
  · exact area19627
  · exact area19669
  · exact area19685
  · exact area19687
  · exact area19688
  · exact area19689
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0651
