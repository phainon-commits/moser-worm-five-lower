import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0620
def c8451 : Cut := ⟨8451,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f8451 : AnnotatedLeaf := [⟨⟨762626733884554,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26978181091281904,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23381371164416102,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8880179361682484,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 3 9 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12055235686662890,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩]
def t8451 : CornerProof.Search := .done
def c8452 : Cut := ⟨8452,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f8452 : AnnotatedLeaf := [⟨⟨10930562705598622,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1773284136938128,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12557521432025295,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨44025867800412693,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2770357962953196,[0, 9, 6, 2, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 3 7 true (.side 12 true) .terminal .terminal))⟩]
def t8452 : CornerProof.Search := .done
def c8460 : Cut := ⟨8460,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f8460 : AnnotatedLeaf := [⟨⟨762626733884554,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26978181091281904,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23381371164416102,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8880179361682484,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 3 9 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12055235686662890,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩]
def t8460 : CornerProof.Search := .done
def c8473 : Cut := ⟨8473,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,-15851950112403)]⟩
def f8473 : AnnotatedLeaf := [⟨⟨6060210543977531,[6, 2, 7, 10, 1, 12, 0]⟩,.terminal⟩,⟨⟨10819464101868726,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1856766103996083,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5196612673339139,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨48124540614746455,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t8473 : CornerProof.Search := .done
def c8493 : Cut := ⟨8493,[(70742377520284405,73100456770960552),(344869090411386463,345311230270888240),(3537118876014220,5305678314021330),(-10878787173485114,-10198862975142295),(-7534522176590841,-7265432098855454),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f8493 : AnnotatedLeaf := [⟨⟨4601192847468396,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨21299018625544897,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19227401852170437,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9408800870011525,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨17521179842732679,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t8493 : CornerProof.Search := .done
def c8494 : Cut := ⟨8494,[(70742377520284405,73100456770960552),(344869090411386463,345311230270888240),(5305678314021330,7074237752028440),(-10878787173485114,-10198862975142295),(-7534522176590841,-7265432098855454),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f8494 : AnnotatedLeaf := [⟨⟨4601192847468396,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨21299018625544897,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19227401852170437,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9408800870011525,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨17521179842732679,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t8494 : CornerProof.Search := .done
def c8519 : Cut := ⟨8519,[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f8519 : AnnotatedLeaf := [⟨⟨11033210632733658,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1525328337134567,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25123764163887232,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8313086970175299,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨26062203933997177,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t8519 : CornerProof.Search := .done
def c8527 : Cut := ⟨8527,[(71921417145622478,73100456770960552),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-101748205085315)]⟩
def f8527 : AnnotatedLeaf := [⟨⟨11033210632733658,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1525328337134567,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25123764163887232,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8313086970175299,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨26062203933997177,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t8527 : CornerProof.Search := .done
def c8558 : Cut := ⟨8558,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f8558 : AnnotatedLeaf := [⟨⟨13504196591553566,[0, 6, 2, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25880810156110553,[2, 7, 1, 11, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19519463655192870,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4462489468472675,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8690634166598269,[0, 9, 6, 2, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t8558 : CornerProof.Search := .done
def c8605 : Cut := ⟨8605,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f8605 : AnnotatedLeaf := [⟨⟨19337048434253438,[9, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨9145930083217551,[9, 2, 1, 11, 7, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5791660609967052,[0, 5, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12500475537053216,[0, 5, 6, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨25282479373436676,[0, 5, 6, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t8605 : CornerProof.Search := .done
def c8606 : Cut := ⟨8606,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f8606 : AnnotatedLeaf := [⟨⟨19337048434253438,[9, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨9145930083217551,[9, 2, 1, 11, 7, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5791660609967052,[0, 5, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12500475537053216,[0, 5, 6, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨25282479373436676,[0, 5, 6, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t8606 : CornerProof.Search := .done
def c8608 : Cut := ⟨8608,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-88298655158136)]⟩
def f8608 : AnnotatedLeaf := [⟨⟨19337048434253438,[9, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨9145930083217551,[9, 2, 1, 11, 7, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5791660609967052,[0, 5, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12500475537053216,[0, 5, 6, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨25282479373436676,[0, 5, 6, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t8608 : CornerProof.Search := .done
def c8612 : Cut := ⟨8612,[(58362461454234633,58951981266903670),(28296951008113761,31834069884127981),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-11839963420357035),(-21757574346970227,-19037877553598949),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,-746070637725838)]⟩
def f8612 : AnnotatedLeaf := [⟨⟨11285516828207432,[5, 6, 10, 1, 11, 4, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3936899000185016,[2, 10, 1, 12, 0, 8]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21649532970260075,[2, 10, 1, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19120944664193798,[4, 0, 9, 2, 1, 11, 7]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16064700575081612,[2, 6, 10, 1, 11, 4, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t8612 : CornerProof.Search := .done
def c8638 : Cut := ⟨8638,[(70742377520284405,71921417145622478),(342216251254375798,343100530973379353),(0,7074237752028440),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f8638 : AnnotatedLeaf := [⟨⟨1468739707096731,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26149899034747652,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26775347277666632,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨11284018906228089,[2, 7, 10, 11, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨6379589112188830,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t8638 : CornerProof.Search := .done
def c8653 : Cut := ⟨8653,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f8653 : AnnotatedLeaf := [⟨⟨8688322198695875,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨16235779858790569,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7238245409905043,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨928585965254266,[0, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨38966660605282181,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t8653 : CornerProof.Search := .done
def c8657 : Cut := ⟨8657,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f8657 : AnnotatedLeaf := [⟨⟨8688322198695875,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨16235779858790569,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7238245409905043,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨928585965254266,[0, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨38966660605282181,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t8657 : CornerProof.Search := .done
def c8684 : Cut := ⟨8684,[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f8684 : AnnotatedLeaf := [⟨⟨10832993851898069,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7024274354815333,[9, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17442588210182580,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16764798483875953,[5, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19992939137155998,[5, 9, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t8684 : CornerProof.Search := .done
def c8685 : Cut := ⟨8685,[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-17678029156913310,-16998104958570491),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,16750690615769644),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f8685 : AnnotatedLeaf := [⟨⟨10832993851898069,[0, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7024274354815333,[9, 7, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17442588210182580,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16764798483875953,[5, 9, 7, 10, 1, 11]⟩,.terminal⟩,⟨⟨19992939137155998,[5, 9, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t8685 : CornerProof.Search := .done
def cuts : List Cut := [c8451,c8452,c8460,c8473,c8493,c8494,c8519,c8527,c8558,c8605,c8606,c8608,c8612,c8638,c8653,c8657,c8684,c8685]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8451,t8451,c8451.box),(f8452,t8452,c8452.box),(f8460,t8460,c8460.box),(f8473,t8473,c8473.box),(f8493,t8493,c8493.box),(f8494,t8494,c8494.box),(f8519,t8519,c8519.box),(f8527,t8527,c8527.box),(f8558,t8558,c8558.box),(f8605,t8605,c8605.box),(f8606,t8606,c8606.box),(f8608,t8608,c8608.box),(f8612,t8612,c8612.box),(f8638,t8638,c8638.box),(f8653,t8653,c8653.box),(f8657,t8657,c8657.box),(f8684,t8684,c8684.box),(f8685,t8685,c8685.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8451 : FifthStrict.CornerKernel.rawCheck f8451 t8451 c8451.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8451 : StrictCut c8451 := physical c8451 f8451 t8451 check8451
theorem check8452 : FifthStrict.CornerKernel.rawCheck f8452 t8452 c8452.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8452 : StrictCut c8452 := physical c8452 f8452 t8452 check8452
theorem check8460 : FifthStrict.CornerKernel.rawCheck f8460 t8460 c8460.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8460 : StrictCut c8460 := physical c8460 f8460 t8460 check8460
theorem check8473 : FifthStrict.CornerKernel.rawCheck f8473 t8473 c8473.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8473 : StrictCut c8473 := physical c8473 f8473 t8473 check8473
theorem check8493 : FifthStrict.CornerKernel.rawCheck f8493 t8493 c8493.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8493 : StrictCut c8493 := physical c8493 f8493 t8493 check8493
theorem check8494 : FifthStrict.CornerKernel.rawCheck f8494 t8494 c8494.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8494 : StrictCut c8494 := physical c8494 f8494 t8494 check8494
theorem check8519 : FifthStrict.CornerKernel.rawCheck f8519 t8519 c8519.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8519 : StrictCut c8519 := physical c8519 f8519 t8519 check8519
theorem check8527 : FifthStrict.CornerKernel.rawCheck f8527 t8527 c8527.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8527 : StrictCut c8527 := physical c8527 f8527 t8527 check8527
theorem check8558 : FifthStrict.CornerKernel.rawCheck f8558 t8558 c8558.box = true := check_of_batch batchCheckOK 8 rfl
theorem area8558 : StrictCut c8558 := physical c8558 f8558 t8558 check8558
theorem check8605 : FifthStrict.CornerKernel.rawCheck f8605 t8605 c8605.box = true := check_of_batch batchCheckOK 9 rfl
theorem area8605 : StrictCut c8605 := physical c8605 f8605 t8605 check8605
theorem check8606 : FifthStrict.CornerKernel.rawCheck f8606 t8606 c8606.box = true := check_of_batch batchCheckOK 10 rfl
theorem area8606 : StrictCut c8606 := physical c8606 f8606 t8606 check8606
theorem check8608 : FifthStrict.CornerKernel.rawCheck f8608 t8608 c8608.box = true := check_of_batch batchCheckOK 11 rfl
theorem area8608 : StrictCut c8608 := physical c8608 f8608 t8608 check8608
theorem check8612 : FifthStrict.CornerKernel.rawCheck f8612 t8612 c8612.box = true := check_of_batch batchCheckOK 12 rfl
theorem area8612 : StrictCut c8612 := physical c8612 f8612 t8612 check8612
theorem check8638 : FifthStrict.CornerKernel.rawCheck f8638 t8638 c8638.box = true := check_of_batch batchCheckOK 13 rfl
theorem area8638 : StrictCut c8638 := physical c8638 f8638 t8638 check8638
theorem check8653 : FifthStrict.CornerKernel.rawCheck f8653 t8653 c8653.box = true := check_of_batch batchCheckOK 14 rfl
theorem area8653 : StrictCut c8653 := physical c8653 f8653 t8653 check8653
theorem check8657 : FifthStrict.CornerKernel.rawCheck f8657 t8657 c8657.box = true := check_of_batch batchCheckOK 15 rfl
theorem area8657 : StrictCut c8657 := physical c8657 f8657 t8657 check8657
theorem check8684 : FifthStrict.CornerKernel.rawCheck f8684 t8684 c8684.box = true := check_of_batch batchCheckOK 16 rfl
theorem area8684 : StrictCut c8684 := physical c8684 f8684 t8684 check8684
theorem check8685 : FifthStrict.CornerKernel.rawCheck f8685 t8685 c8685.box = true := check_of_batch batchCheckOK 17 rfl
theorem area8685 : StrictCut c8685 := physical c8685 f8685 t8685 check8685
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8451
  · exact area8452
  · exact area8460
  · exact area8473
  · exact area8493
  · exact area8494
  · exact area8519
  · exact area8527
  · exact area8558
  · exact area8605
  · exact area8606
  · exact area8608
  · exact area8612
  · exact area8638
  · exact area8653
  · exact area8657
  · exact area8684
  · exact area8685
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0620
