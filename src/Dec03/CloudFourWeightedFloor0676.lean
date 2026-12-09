import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0676
def c28548 : Cut := ⟨28548,[(70742377520284405,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,8842797190035550),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-3229080932824647,-1076360310941549)]⟩
def f28548 : AnnotatedLeaf := [⟨⟨7157876123748273,[6, 2, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18468530831382107,[6, 2, 10, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11394822300925775,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15768035297151709,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19268329484720069,[6, 2, 7, 1, 11, 8, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t28548 : CornerProof.Search := .done
def c28554 : Cut := ⟨28554,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-12918559768513574,-12578597669342164),(-8557309107517070,-7534522176590841),(-13768465016442098,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f28554 : AnnotatedLeaf := [⟨⟨16285148278369139,[6, 2, 1, 5, 12, 0, 9]⟩,.terminal⟩,⟨⟨11407164697327726,[0, 9, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨15871100442696762,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨15103264952039120,[6, 2, 1, 3, 12, 0, 9]⟩,.terminal⟩,⟨⟨13390915667495186,[2, 7, 1, 4, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩]
def t28554 : CornerProof.Search := .done
def c28568 : Cut := ⟨28568,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-14958332363542032,-14278408165199213),(-10225422953944712,-9687242798473938),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f28568 : AnnotatedLeaf := [⟨⟨15332236516845062,[2, 10, 1, 3, 4, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨873089513097849,[0, 9, 6, 2, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17721072148222315,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13522145431156670,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24609050428606037,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28568 : CornerProof.Search := .done
def c28570 : Cut := ⟨28570,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-10763603109415486,-9687242798473938),(-4079545190056918,-1359848396685640),(-4305441243766195,-90721231469691)]⟩
def f28570 : AnnotatedLeaf := [⟨⟨12499652855502085,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨27182652251505267,[0, 9, 6, 2, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20578767520799540,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3921087694492549,[0, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7875433715628492,[0, 9, 6, 2, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t28570 : CornerProof.Search := .done
def c28576 : Cut := ⟨28576,[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f28576 : AnnotatedLeaf := [⟨⟨7044511074538028,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16884965673976308,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨997492840923979,[6, 2, 10, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨11686354632580326,[0, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨35444269815909292,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28576 : CornerProof.Search := .done
def c28581 : Cut := ⟨28581,[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f28581 : AnnotatedLeaf := [⟨⟨2512155934562485,[6, 2, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17023080138678433,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10038721295446875,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨9027609352079452,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33456027317160687,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28581 : CornerProof.Search := .done
def c28582 : Cut := ⟨28582,[(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(3537118876014220,10611356628042660),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-2152720621883098,-1076360310941549)]⟩
def f28582 : AnnotatedLeaf := [⟨⟨20317902601250800,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨17743785854784575,[2, 7, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5941726314158560,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7618795838661205,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20435383429072793,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩]
def t28582 : CornerProof.Search := .done
def c28583 : Cut := ⟨28583,[(73100456770960552,74279496396298625),(348406209287400683,350174768725407793),(3537118876014220,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-2152720621883098,-1076360310941549)]⟩
def f28583 : AnnotatedLeaf := [⟨⟨20317902601250800,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨17743785854784575,[2, 7, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5941726314158560,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7618795838661205,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20435383429072793,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩]
def t28583 : CornerProof.Search := .done
def c28589 : Cut := ⟨28589,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,10611356628042660),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,0),(-2152720621883098,-1076360310941549)]⟩
def f28589 : AnnotatedLeaf := [⟨⟨7044511074538028,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16884965673976308,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨997492840923979,[6, 2, 10, 1, 3, 4, 0]⟩,(.rotate 4 .terminal)⟩,⟨⟨11686354632580326,[0, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨35444269815909292,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28589 : CornerProof.Search := .done
def c28590 : Cut := ⟨28590,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-9687242798473938,-9149062643003164),(-3399620991714099,0),(-3229080932824647,-1076360310941549)]⟩
def f28590 : AnnotatedLeaf := [⟨⟨17721317954396897,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16748477383517246,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨32231484055076138,[0, 9, 6, 2, 7, 1, 11, 3, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2690426424902746,[2, 10, 1, 11, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2665888220034908,[2, 7, 10, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t28590 : CornerProof.Search := .done
def c28604 : Cut := ⟨28604,[(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2039772595028460,-1699810495857050),(-8072702332061615,-7534522176590841),(-5439393586742557,-1359848396685640),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,0)]⟩
def f28604 : AnnotatedLeaf := [⟨⟨813673776229203,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨8171607729118553,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13431051747414448,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31181640072999574,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18459620712166156,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t28604 : CornerProof.Search := .done
def c28622 : Cut := ⟨28622,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-7534522176590841,-6996342021120067),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f28622 : AnnotatedLeaf := [⟨⟨4348647049208929,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16580633468861035,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7269223120935382,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33979054481181226,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9880035917741362,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t28622 : CornerProof.Search := .done
def c28674 : Cut := ⟨28674,[(70742377520284405,75458536021636699),(339563412097365133,360786125353450453),(14148475504056880,17685594380071100),(-9518938776799475,-8159090380113836),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f28674 : AnnotatedLeaf := [⟨⟨13635761031212635,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6520657639651825,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27569505866573564,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20185244014351467,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4146425486138442,[0, 9, 2, 7, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t28674 : CornerProof.Search := .done
def c28707 : Cut := ⟨28707,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f28707 : AnnotatedLeaf := [⟨⟨1607208031365419,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23938285621080454,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16246577073221163,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11291202555241715,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18974320757019183,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28707 : CornerProof.Search := .done
def c28730 : Cut := ⟨28730,[(56593902016227524,66026219018932111),(343100530973379353,346637649849393573),(0,14148475504056880),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f28730 : AnnotatedLeaf := [⟨⟨2014989738653991,[0, 9, 6, 2, 1, 8, 4, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨423637836757286,[0, 6, 2, 7, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1957185208716555,[0, 6, 2, 7, 10, 1, 8, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨27813080854906854,[0, 6, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨39848700398893248,[0, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t28730 : CornerProof.Search := .done
def c28734 : Cut := ⟨28734,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,-679924198342820),(-8610882487532389,-6458161865649292),(-339962099171410,0),(-2152720621883098,-1076360310941549)]⟩
def f28734 : AnnotatedLeaf := [⟨⟨4806956766008213,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨2337801993321395,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26239138906199112,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21330960820233187,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨17342735552166026,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t28734 : CornerProof.Search := .done
def c28735 : Cut := ⟨28735,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f28735 : AnnotatedLeaf := [⟨⟨4806956766008213,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨2337801993321395,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26239138906199112,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21330960820233187,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17342735552166026,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t28735 : CornerProof.Search := .done
def c28736 : Cut := ⟨28736,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f28736 : AnnotatedLeaf := [⟨⟨4806956766008213,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2337801993321395,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26239138906199112,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21330960820233187,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17342735552166026,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t28736 : CornerProof.Search := .done
def cuts : List Cut := [c28548,c28554,c28568,c28570,c28576,c28581,c28582,c28583,c28589,c28590,c28604,c28622,c28674,c28707,c28730,c28734,c28735,c28736]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28548,t28548,c28548.box),(f28554,t28554,c28554.box),(f28568,t28568,c28568.box),(f28570,t28570,c28570.box),(f28576,t28576,c28576.box),(f28581,t28581,c28581.box),(f28582,t28582,c28582.box),(f28583,t28583,c28583.box),(f28589,t28589,c28589.box),(f28590,t28590,c28590.box),(f28604,t28604,c28604.box),(f28622,t28622,c28622.box),(f28674,t28674,c28674.box),(f28707,t28707,c28707.box),(f28730,t28730,c28730.box),(f28734,t28734,c28734.box),(f28735,t28735,c28735.box),(f28736,t28736,c28736.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28548 : FifthStrict.CornerKernel.rawCheck f28548 t28548 c28548.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28548 : StrictCut c28548 := physical c28548 f28548 t28548 check28548
theorem check28554 : FifthStrict.CornerKernel.rawCheck f28554 t28554 c28554.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28554 : StrictCut c28554 := physical c28554 f28554 t28554 check28554
theorem check28568 : FifthStrict.CornerKernel.rawCheck f28568 t28568 c28568.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28568 : StrictCut c28568 := physical c28568 f28568 t28568 check28568
theorem check28570 : FifthStrict.CornerKernel.rawCheck f28570 t28570 c28570.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28570 : StrictCut c28570 := physical c28570 f28570 t28570 check28570
theorem check28576 : FifthStrict.CornerKernel.rawCheck f28576 t28576 c28576.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28576 : StrictCut c28576 := physical c28576 f28576 t28576 check28576
theorem check28581 : FifthStrict.CornerKernel.rawCheck f28581 t28581 c28581.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28581 : StrictCut c28581 := physical c28581 f28581 t28581 check28581
theorem check28582 : FifthStrict.CornerKernel.rawCheck f28582 t28582 c28582.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28582 : StrictCut c28582 := physical c28582 f28582 t28582 check28582
theorem check28583 : FifthStrict.CornerKernel.rawCheck f28583 t28583 c28583.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28583 : StrictCut c28583 := physical c28583 f28583 t28583 check28583
theorem check28589 : FifthStrict.CornerKernel.rawCheck f28589 t28589 c28589.box = true := check_of_batch batchCheckOK 8 rfl
theorem area28589 : StrictCut c28589 := physical c28589 f28589 t28589 check28589
theorem check28590 : FifthStrict.CornerKernel.rawCheck f28590 t28590 c28590.box = true := check_of_batch batchCheckOK 9 rfl
theorem area28590 : StrictCut c28590 := physical c28590 f28590 t28590 check28590
theorem check28604 : FifthStrict.CornerKernel.rawCheck f28604 t28604 c28604.box = true := check_of_batch batchCheckOK 10 rfl
theorem area28604 : StrictCut c28604 := physical c28604 f28604 t28604 check28604
theorem check28622 : FifthStrict.CornerKernel.rawCheck f28622 t28622 c28622.box = true := check_of_batch batchCheckOK 11 rfl
theorem area28622 : StrictCut c28622 := physical c28622 f28622 t28622 check28622
theorem check28674 : FifthStrict.CornerKernel.rawCheck f28674 t28674 c28674.box = true := check_of_batch batchCheckOK 12 rfl
theorem area28674 : StrictCut c28674 := physical c28674 f28674 t28674 check28674
theorem check28707 : FifthStrict.CornerKernel.rawCheck f28707 t28707 c28707.box = true := check_of_batch batchCheckOK 13 rfl
theorem area28707 : StrictCut c28707 := physical c28707 f28707 t28707 check28707
theorem check28730 : FifthStrict.CornerKernel.rawCheck f28730 t28730 c28730.box = true := check_of_batch batchCheckOK 14 rfl
theorem area28730 : StrictCut c28730 := physical c28730 f28730 t28730 check28730
theorem check28734 : FifthStrict.CornerKernel.rawCheck f28734 t28734 c28734.box = true := check_of_batch batchCheckOK 15 rfl
theorem area28734 : StrictCut c28734 := physical c28734 f28734 t28734 check28734
theorem check28735 : FifthStrict.CornerKernel.rawCheck f28735 t28735 c28735.box = true := check_of_batch batchCheckOK 16 rfl
theorem area28735 : StrictCut c28735 := physical c28735 f28735 t28735 check28735
theorem check28736 : FifthStrict.CornerKernel.rawCheck f28736 t28736 c28736.box = true := check_of_batch batchCheckOK 17 rfl
theorem area28736 : StrictCut c28736 := physical c28736 f28736 t28736 check28736
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28548
  · exact area28554
  · exact area28568
  · exact area28570
  · exact area28576
  · exact area28581
  · exact area28582
  · exact area28583
  · exact area28589
  · exact area28590
  · exact area28604
  · exact area28622
  · exact area28674
  · exact area28707
  · exact area28730
  · exact area28734
  · exact area28735
  · exact area28736
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0676
