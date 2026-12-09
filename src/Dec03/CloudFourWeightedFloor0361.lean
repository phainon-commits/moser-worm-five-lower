import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0361
def c31588 : Cut := ⟨31588,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-19717801751941769,-19037877553598949),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f31588 : AnnotatedLeaf := [⟨⟨9794034386623561,[4, 6, 2, 7, 1, 11, 3]⟩,(.rotate 1 .terminal)⟩,⟨⟨6867205949520032,[4, 9, 6, 2, 7, 1, 11]⟩,(.rotate 4 .terminal)⟩,⟨⟨55396353701784342,[4, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t31588 : CornerProof.Search := .done
def c31589 : Cut := ⟨31589,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-19717801751941769,-19037877553598949),(-8610882487532389,-8341792409797002),(-17678029156913310,-16318180760227671),(-10494513031680099,-10225422953944712),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f31589 : AnnotatedLeaf := [⟨⟨24651841373828055,[4, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6436937294888482,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨40968815369211398,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31589 : CornerProof.Search := .done
def c31596 : Cut := ⟨31596,[(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,8842797190035550),(-19037877553598949,-18697915454427540),(-10763603109415486,-10225422953944712),(-18017991256084720,-17678029156913310),(-12378143575827809,-11839963420357035),(-4079545190056918,-2719696793371279),(-4163625413516089,-3229080932824647)]⟩
def f31596 : AnnotatedLeaf := [⟨⟨14791413216767382,[4, 9, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29758790501714633,[4, 9, 6, 2, 10, 1, 11, 8, 12, 0]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨27507390319445919,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31596 : CornerProof.Search := .done
def c31614 : Cut := ⟨31614,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-9687242798473938),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-6458161865649292,-2152720621883098)]⟩
def f31614 : AnnotatedLeaf := [⟨⟨12171853348621138,[4, 9, 6, 2, 7, 1, 11]⟩,(.rotate 4 .terminal)⟩,⟨⟨4931857148115509,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨54953883541191287,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31614 : CornerProof.Search := .done
def c31616 : Cut := ⟨31616,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,10611356628042660),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f31616 : AnnotatedLeaf := [⟨⟨13746714422438633,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23663902865460792,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨34646976750028510,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t31616 : CornerProof.Search := .done
def c31626 : Cut := ⟨31626,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-12578597669342164,-12238635570170754),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-3399620991714099,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f31626 : AnnotatedLeaf := [⟨⟨26560257449133644,[0, 9, 6, 2, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11510676140331985,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨33986660448462305,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t31626 : CornerProof.Search := .done
def c31635 : Cut := ⟨31635,[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(-10763603109415486,-10225422953944712),(-16318180760227671,-14958332363542032),(-12378143575827809,-11839963420357035),(-4079545190056918,0),(-4305441243766195,-3229080932824647)]⟩
def f31635 : AnnotatedLeaf := [⟨⟨698565083589265,[4, 9, 6, 2, 7, 1, 11]⟩,(.rotate 4 .terminal)⟩,⟨⟨35492403675652552,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35866625278686117,[4, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31635 : CornerProof.Search := .done
def c31648 : Cut := ⟨31648,[(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f31648 : AnnotatedLeaf := [⟨⟨21745700048106310,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨20699118618764846,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨29612775371056779,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩]
def t31648 : CornerProof.Search := .done
def c31649 : Cut := ⟨31649,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-12918559768513574,-12238635570170754),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]⟩
def f31649 : AnnotatedLeaf := [⟨⟨21745700048106310,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨20699118618764846,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨29612775371056779,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31649 : CornerProof.Search := .done
def c31650 : Cut := ⟨31650,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,8842797190035550),(-14278408165199213,-13598483966856393),(-9687242798473938,-9149062643003164),(-12918559768513574,-12238635570170754),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]⟩
def f31650 : AnnotatedLeaf := [⟨⟨3248584110035961,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨65772530011825529,[6, 2, 7, 10, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3036479916066445,[0, 9, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t31650 : CornerProof.Search := .done
def c31691 : Cut := ⟨31691,[(70742377520284405,75458536021636699),(343100530973379353,353711887601422013),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-12916323731298583,-11839963420357035),(-8159090380113836,-2719696793371279),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-5381801554707744,-4305441243766195)]⟩
def f31691 : AnnotatedLeaf := [⟨⟨30767366522175079,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36533299472594047,[0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4756928043158808,[0, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31691 : CornerProof.Search := .done
def c31699 : Cut := ⟨31699,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]⟩
def f31699 : AnnotatedLeaf := [⟨⟨20150712337778585,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13734180450048014,[2, 7, 10, 1, 11, 3, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨38172701250101336,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31699 : CornerProof.Search := .done
def c31703 : Cut := ⟨31703,[(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-9149062643003164,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-679924198342820),(-2152720621883098,-1614540466412324)]⟩
def f31703 : AnnotatedLeaf := [⟨⟨8761277287517144,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨39096966898215424,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24199349852195367,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 12 true) .terminal .terminal))⟩]
def t31703 : CornerProof.Search := .done
def c31721 : Cut := ⟨31721,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(5305678314021330,7074237752028440),(-11218749272656524,-10878787173485114),(-8610882487532389,-8072702332061615),(-11558711371827934,-11218749272656524),(-9687242798473938,-9149062643003164),(-2719696793371279,-679924198342820),(-2152720621883098,-1076360310941549)]⟩
def f31721 : AnnotatedLeaf := [⟨⟨6271900046705463,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨37308849016155990,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28476844975066481,[0, 9, 6, 2, 7, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩]
def t31721 : CornerProof.Search := .done
def c31724 : Cut := ⟨31724,[(0,9432317002704587),(435065621749749076,438602740625763297),(0,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-7479166181771017,-6799241983428197),(8610882487532388,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]⟩
def f31724 : AnnotatedLeaf := [⟨⟨5914299104197497,[4, 0, 2, 6, 10, 1]⟩,.terminal⟩,⟨⟨4201613456516943,[6, 1, 4, 8, 12, 0, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨61941681477213494,[6, 1, 7, 4, 8, 0, 2]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t31724 : CornerProof.Search := .done
def c31726 : Cut := ⟨31726,[(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(11368858796872405,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f31726 : AnnotatedLeaf := [⟨⟨6296328579890637,[0, 2, 6, 10, 1, 4, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21256596230264541,[0, 2, 10, 1, 11, 7, 4, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨44504669227772756,[0, 2, 6, 10, 1, 11, 4, 8, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t31726 : CornerProof.Search := .done
def c31738 : Cut := ⟨31738,[(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,1076360310941548),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(-4291754624354631,0)]⟩
def f31738 : AnnotatedLeaf := [⟨⟨35640545514140841,[4, 0, 6, 2, 10, 1, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3496292829371434,[2, 10, 1, 4, 9, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨32920755694415660,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31738 : CornerProof.Search := .done
def c31739 : Cut := ⟨31739,[(58951981266903670,61310060517579817),(343100530973379353,350174768725407793),(7074237752028440,14148475504056880),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31739 : AnnotatedLeaf := [⟨⟨12781932211134986,[0, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28244889418130570,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31030772408662378,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t31739 : CornerProof.Search := .done
def cuts : List Cut := [c31588,c31589,c31596,c31614,c31616,c31626,c31635,c31648,c31649,c31650,c31691,c31699,c31703,c31721,c31724,c31726,c31738,c31739]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31588,t31588,c31588.box),(f31589,t31589,c31589.box),(f31596,t31596,c31596.box),(f31614,t31614,c31614.box),(f31616,t31616,c31616.box),(f31626,t31626,c31626.box),(f31635,t31635,c31635.box),(f31648,t31648,c31648.box),(f31649,t31649,c31649.box),(f31650,t31650,c31650.box),(f31691,t31691,c31691.box),(f31699,t31699,c31699.box),(f31703,t31703,c31703.box),(f31721,t31721,c31721.box),(f31724,t31724,c31724.box),(f31726,t31726,c31726.box),(f31738,t31738,c31738.box),(f31739,t31739,c31739.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31588 : FifthStrict.CornerKernel.rawCheck f31588 t31588 c31588.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31588 : StrictCut c31588 := physical c31588 f31588 t31588 check31588
theorem check31589 : FifthStrict.CornerKernel.rawCheck f31589 t31589 c31589.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31589 : StrictCut c31589 := physical c31589 f31589 t31589 check31589
theorem check31596 : FifthStrict.CornerKernel.rawCheck f31596 t31596 c31596.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31596 : StrictCut c31596 := physical c31596 f31596 t31596 check31596
theorem check31614 : FifthStrict.CornerKernel.rawCheck f31614 t31614 c31614.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31614 : StrictCut c31614 := physical c31614 f31614 t31614 check31614
theorem check31616 : FifthStrict.CornerKernel.rawCheck f31616 t31616 c31616.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31616 : StrictCut c31616 := physical c31616 f31616 t31616 check31616
theorem check31626 : FifthStrict.CornerKernel.rawCheck f31626 t31626 c31626.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31626 : StrictCut c31626 := physical c31626 f31626 t31626 check31626
theorem check31635 : FifthStrict.CornerKernel.rawCheck f31635 t31635 c31635.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31635 : StrictCut c31635 := physical c31635 f31635 t31635 check31635
theorem check31648 : FifthStrict.CornerKernel.rawCheck f31648 t31648 c31648.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31648 : StrictCut c31648 := physical c31648 f31648 t31648 check31648
theorem check31649 : FifthStrict.CornerKernel.rawCheck f31649 t31649 c31649.box = true := check_of_batch batchCheckOK 8 rfl
theorem area31649 : StrictCut c31649 := physical c31649 f31649 t31649 check31649
theorem check31650 : FifthStrict.CornerKernel.rawCheck f31650 t31650 c31650.box = true := check_of_batch batchCheckOK 9 rfl
theorem area31650 : StrictCut c31650 := physical c31650 f31650 t31650 check31650
theorem check31691 : FifthStrict.CornerKernel.rawCheck f31691 t31691 c31691.box = true := check_of_batch batchCheckOK 10 rfl
theorem area31691 : StrictCut c31691 := physical c31691 f31691 t31691 check31691
theorem check31699 : FifthStrict.CornerKernel.rawCheck f31699 t31699 c31699.box = true := check_of_batch batchCheckOK 11 rfl
theorem area31699 : StrictCut c31699 := physical c31699 f31699 t31699 check31699
theorem check31703 : FifthStrict.CornerKernel.rawCheck f31703 t31703 c31703.box = true := check_of_batch batchCheckOK 12 rfl
theorem area31703 : StrictCut c31703 := physical c31703 f31703 t31703 check31703
theorem check31721 : FifthStrict.CornerKernel.rawCheck f31721 t31721 c31721.box = true := check_of_batch batchCheckOK 13 rfl
theorem area31721 : StrictCut c31721 := physical c31721 f31721 t31721 check31721
theorem check31724 : FifthStrict.CornerKernel.rawCheck f31724 t31724 c31724.box = true := check_of_batch batchCheckOK 14 rfl
theorem area31724 : StrictCut c31724 := physical c31724 f31724 t31724 check31724
theorem check31726 : FifthStrict.CornerKernel.rawCheck f31726 t31726 c31726.box = true := check_of_batch batchCheckOK 15 rfl
theorem area31726 : StrictCut c31726 := physical c31726 f31726 t31726 check31726
theorem check31738 : FifthStrict.CornerKernel.rawCheck f31738 t31738 c31738.box = true := check_of_batch batchCheckOK 16 rfl
theorem area31738 : StrictCut c31738 := physical c31738 f31738 t31738 check31738
theorem check31739 : FifthStrict.CornerKernel.rawCheck f31739 t31739 c31739.box = true := check_of_batch batchCheckOK 17 rfl
theorem area31739 : StrictCut c31739 := physical c31739 f31739 t31739 check31739
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31588
  · exact area31589
  · exact area31596
  · exact area31614
  · exact area31616
  · exact area31626
  · exact area31635
  · exact area31648
  · exact area31649
  · exact area31650
  · exact area31691
  · exact area31699
  · exact area31703
  · exact area31721
  · exact area31724
  · exact area31726
  · exact area31738
  · exact area31739
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0361
