import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0693
def c31687 : Cut := ⟨31687,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f31687 : AnnotatedLeaf := [⟨⟨25218906344923932,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26591667714662747,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10053688234189305,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5198894737342320,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4994437006809629,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩]
def t31687 : CornerProof.Search := .done
def c31693 : Cut := ⟨31693,[(70742377520284405,75458536021636699),(382008838609535774,385545957485549994),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f31693 : AnnotatedLeaf := [⟨⟨11807871634103520,[0, 5, 2, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19207796421984597,[2, 10, 1, 8, 4, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10398786751786126,[0, 5, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27360795629559218,[2, 7, 1, 8, 4, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3282343600494472,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t31693 : CornerProof.Search := .done
def c31695 : Cut := ⟨31695,[(71921417145622478,72510936958291515),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-9687242798473938,-8610882487532389),(-11898673470999344,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f31695 : AnnotatedLeaf := [⟨⟨1770544364870902,[0, 9, 6, 2, 1, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨7775633875828368,[6, 2, 1, 11, 12, 0, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14524221640462112,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17618865080378166,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30368329076388385,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t31695 : CornerProof.Search := .done
def c31706 : Cut := ⟨31706,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f31706 : AnnotatedLeaf := [⟨⟨12994584848659414,[6, 2, 1, 11, 8, 5, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨5158991192478146,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35105043342199936,[2, 10, 1, 11, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9384446421417468,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9414528233172970,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31706 : CornerProof.Search := .done
def c31707 : Cut := ⟨31707,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8072702332061615,-7534522176590841),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f31707 : AnnotatedLeaf := [⟨⟨12994584848659414,[6, 2, 1, 11, 8, 5, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨5158991192478146,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35105043342199936,[2, 10, 1, 11, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9384446421417468,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9414528233172970,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31707 : CornerProof.Search := .done
def c31711 : Cut := ⟨31711,[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10763603109415486,-10225422953944712),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f31711 : AnnotatedLeaf := [⟨⟨16560292801922641,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨16276771822453914,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4931168195596576,[0, 9, 6, 2, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32060143538123536,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2229217679831266,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31711 : CornerProof.Search := .done
def c31713 : Cut := ⟨31713,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f31713 : AnnotatedLeaf := [⟨⟨24192706381863390,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10144658486559333,[0, 9, 6, 2, 10, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12606314871491314,[6, 2, 10, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨16931863854605837,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8182050443408059,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩]
def t31713 : CornerProof.Search := .done
def c31714 : Cut := ⟨31714,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f31714 : AnnotatedLeaf := [⟨⟨1619146245327185,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨3504946085229206,[2, 7, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23280397408955680,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩,⟨⟨16368309371270720,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27284794927145142,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31714 : CornerProof.Search := .done
def c31742 : Cut := ⟨31742,[(61310060517579817,63668139768255964),(339563412097365133,346637649849393573),(0,3537118876014220),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-1076360310941549,0)]⟩
def f31742 : AnnotatedLeaf := [⟨⟨6096680699856658,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2556568923434707,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨35941284476040475,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12161065546321191,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15301994392274902,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t31742 : CornerProof.Search := .done
def c31771 : Cut := ⟨31771,[(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-6799241983428197,-6119317785085377),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f31771 : AnnotatedLeaf := [⟨⟨2485086058210257,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨17242936072653872,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18598846846084511,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26356829637792537,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7373895423186756,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩]
def t31771 : CornerProof.Search := .done
def c31773 : Cut := ⟨31773,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f31773 : AnnotatedLeaf := [⟨⟨2485086058210257,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17242936072653872,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18598846846084511,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26356829637792537,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7373895423186756,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩]
def t31773 : CornerProof.Search := .done
def c31776 : Cut := ⟨31776,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(14148475504056880,17685594380071100),(-10878787173485114,-9518938776799475),(-12167287203002143,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-8610882487532389,-4305441243766195)]⟩
def f31776 : AnnotatedLeaf := [⟨⟨8878637905632367,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8126256176342692,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26309240974940797,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16164047100458297,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12579411880553781,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31776 : CornerProof.Search := .done
def c31783 : Cut := ⟨31783,[(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f31783 : AnnotatedLeaf := [⟨⟨13874632590330951,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13575553655166454,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6670297332826724,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35467548273280297,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2469562186323508,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31783 : CornerProof.Search := .done
def c31807 : Cut := ⟨31807,[(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-3229080932824647,0)]⟩
def f31807 : AnnotatedLeaf := [⟨⟨17173773914033350,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12498761587620191,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1273174533459841,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11943014798973540,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨29168869203841012,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t31807 : CornerProof.Search := .done
def c31809 : Cut := ⟨31809,[(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,10611356628042660),(2039772595028458,2719696793371278),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-1076360310941549)]⟩
def f31809 : AnnotatedLeaf := [⟨⟨2468982845736426,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1519350440652531,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨14939240178508966,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30040534715637149,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23089485857392861,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31809 : CornerProof.Search := .done
def c31824 : Cut := ⟨31824,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f31824 : AnnotatedLeaf := [⟨⟨15894793612263679,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18951955502007370,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6944119216589799,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9754562965991841,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20512162741075244,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t31824 : CornerProof.Search := .done
def c31838 : Cut := ⟨31838,[(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-339962099171410,0),(-10763603109415486,-8610882487532389),(4079545190056917,4419507289228326),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f31838 : AnnotatedLeaf := [⟨⟨9795934823812782,[0, 9, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨6676120372382402,[0, 9, 2, 7, 1, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨17062062127069386,[2, 7, 10, 1, 8, 5, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10755468228638699,[0, 9, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨27768008486024665,[0, 2, 7, 10, 1, 3, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t31838 : CornerProof.Search := .done
def c31842 : Cut := ⟨31842,[(66026219018932111,67205258644270184),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5381801554707744,-5112711476972357),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f31842 : AnnotatedLeaf := [⟨⟨4676578709717342,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4557535385026231,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨34469935167234375,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23264855643505212,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨5088689132444773,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩]
def t31842 : CornerProof.Search := .done
def cuts : List Cut := [c31687,c31693,c31695,c31706,c31707,c31711,c31713,c31714,c31742,c31771,c31773,c31776,c31783,c31807,c31809,c31824,c31838,c31842]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31687,t31687,c31687.box),(f31693,t31693,c31693.box),(f31695,t31695,c31695.box),(f31706,t31706,c31706.box),(f31707,t31707,c31707.box),(f31711,t31711,c31711.box),(f31713,t31713,c31713.box),(f31714,t31714,c31714.box),(f31742,t31742,c31742.box),(f31771,t31771,c31771.box),(f31773,t31773,c31773.box),(f31776,t31776,c31776.box),(f31783,t31783,c31783.box),(f31807,t31807,c31807.box),(f31809,t31809,c31809.box),(f31824,t31824,c31824.box),(f31838,t31838,c31838.box),(f31842,t31842,c31842.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31687 : FifthStrict.CornerKernel.rawCheck f31687 t31687 c31687.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31687 : StrictCut c31687 := physical c31687 f31687 t31687 check31687
theorem check31693 : FifthStrict.CornerKernel.rawCheck f31693 t31693 c31693.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31693 : StrictCut c31693 := physical c31693 f31693 t31693 check31693
theorem check31695 : FifthStrict.CornerKernel.rawCheck f31695 t31695 c31695.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31695 : StrictCut c31695 := physical c31695 f31695 t31695 check31695
theorem check31706 : FifthStrict.CornerKernel.rawCheck f31706 t31706 c31706.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31706 : StrictCut c31706 := physical c31706 f31706 t31706 check31706
theorem check31707 : FifthStrict.CornerKernel.rawCheck f31707 t31707 c31707.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31707 : StrictCut c31707 := physical c31707 f31707 t31707 check31707
theorem check31711 : FifthStrict.CornerKernel.rawCheck f31711 t31711 c31711.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31711 : StrictCut c31711 := physical c31711 f31711 t31711 check31711
theorem check31713 : FifthStrict.CornerKernel.rawCheck f31713 t31713 c31713.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31713 : StrictCut c31713 := physical c31713 f31713 t31713 check31713
theorem check31714 : FifthStrict.CornerKernel.rawCheck f31714 t31714 c31714.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31714 : StrictCut c31714 := physical c31714 f31714 t31714 check31714
theorem check31742 : FifthStrict.CornerKernel.rawCheck f31742 t31742 c31742.box = true := check_of_batch batchCheckOK 8 rfl
theorem area31742 : StrictCut c31742 := physical c31742 f31742 t31742 check31742
theorem check31771 : FifthStrict.CornerKernel.rawCheck f31771 t31771 c31771.box = true := check_of_batch batchCheckOK 9 rfl
theorem area31771 : StrictCut c31771 := physical c31771 f31771 t31771 check31771
theorem check31773 : FifthStrict.CornerKernel.rawCheck f31773 t31773 c31773.box = true := check_of_batch batchCheckOK 10 rfl
theorem area31773 : StrictCut c31773 := physical c31773 f31773 t31773 check31773
theorem check31776 : FifthStrict.CornerKernel.rawCheck f31776 t31776 c31776.box = true := check_of_batch batchCheckOK 11 rfl
theorem area31776 : StrictCut c31776 := physical c31776 f31776 t31776 check31776
theorem check31783 : FifthStrict.CornerKernel.rawCheck f31783 t31783 c31783.box = true := check_of_batch batchCheckOK 12 rfl
theorem area31783 : StrictCut c31783 := physical c31783 f31783 t31783 check31783
theorem check31807 : FifthStrict.CornerKernel.rawCheck f31807 t31807 c31807.box = true := check_of_batch batchCheckOK 13 rfl
theorem area31807 : StrictCut c31807 := physical c31807 f31807 t31807 check31807
theorem check31809 : FifthStrict.CornerKernel.rawCheck f31809 t31809 c31809.box = true := check_of_batch batchCheckOK 14 rfl
theorem area31809 : StrictCut c31809 := physical c31809 f31809 t31809 check31809
theorem check31824 : FifthStrict.CornerKernel.rawCheck f31824 t31824 c31824.box = true := check_of_batch batchCheckOK 15 rfl
theorem area31824 : StrictCut c31824 := physical c31824 f31824 t31824 check31824
theorem check31838 : FifthStrict.CornerKernel.rawCheck f31838 t31838 c31838.box = true := check_of_batch batchCheckOK 16 rfl
theorem area31838 : StrictCut c31838 := physical c31838 f31838 t31838 check31838
theorem check31842 : FifthStrict.CornerKernel.rawCheck f31842 t31842 c31842.box = true := check_of_batch batchCheckOK 17 rfl
theorem area31842 : StrictCut c31842 := physical c31842 f31842 t31842 check31842
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31687
  · exact area31693
  · exact area31695
  · exact area31706
  · exact area31707
  · exact area31711
  · exact area31713
  · exact area31714
  · exact area31742
  · exact area31771
  · exact area31773
  · exact area31776
  · exact area31783
  · exact area31807
  · exact area31809
  · exact area31824
  · exact area31838
  · exact area31842
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0693
