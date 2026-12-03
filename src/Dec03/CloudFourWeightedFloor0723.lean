import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0723
def c12661 : Cut := ⟨12661,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f12661 : AnnotatedLeaf := [⟨⟨5167525328469037,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4021701929220490,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8767184704430284,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35511865999456632,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8541946284352995,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨10047369791998495,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12661 : CornerProof.Search := .done
theorem check12661 : FifthStrict.CornerKernel.rawCheck f12661 t12661 c12661.box = true := by decide +kernel
theorem area12661 : StrictCut c12661 := physical c12661 f12661 t12661 check12661
def c12662 : Cut := ⟨12662,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f12662 : AnnotatedLeaf := [⟨⟨5167525328469037,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4021701929220490,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8767184704430284,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35511865999456632,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8541946284352995,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨10047369791998495,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12662 : CornerProof.Search := .done
theorem check12662 : FifthStrict.CornerKernel.rawCheck f12662 t12662 c12662.box = true := by decide +kernel
theorem area12662 : StrictCut c12662 := physical c12662 f12662 t12662 check12662
def c12664 : Cut := ⟨12664,[(66026219018932111,68384298269608258),(336026293221350912,337794852659358022),(0,7074237752028440),(-679924198342820,0),(-5381801554707744,-4305441243766195),(-5439393586742557,-1359848396685640),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f12664 : AnnotatedLeaf := [⟨⟨9280194854073234,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨6271240647662422,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6243222781603030,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3808403956878443,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨24577057505371543,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21877474292339260,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t12664 : CornerProof.Search := .done
theorem check12664 : FifthStrict.CornerKernel.rawCheck f12664 t12664 c12664.box = true := by decide +kernel
theorem area12664 : StrictCut c12664 := physical c12664 f12664 t12664 check12664
def c12752 : Cut := ⟨12752,[(66026219018932111,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-17678029156913310,-16318180760227671),(-11839963420357035,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f12752 : AnnotatedLeaf := [⟨⟨7801076979937596,[4, 0, 6, 2, 7, 1, 11, 3]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17562569292402501,[4, 9, 6, 2, 7, 1, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14454178848811079,[4, 9, 6, 2, 7, 1, 8]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7187983804149953,[4, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14729240555537171,[4, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10322544557089633,[4, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t12752 : CornerProof.Search := .done
theorem check12752 : FifthStrict.CornerKernel.rawCheck f12752 t12752 c12752.box = true := by decide +kernel
theorem area12752 : StrictCut c12752 := physical c12752 f12752 t12752 check12752
def c12776 : Cut := ⟨12776,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f12776 : AnnotatedLeaf := [⟨⟨6537146290681637,[0, 9, 6, 2, 10, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11659905483689400,[4, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2047820691739977,[0, 9, 6, 2, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨31287751653740374,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13626963447490153,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6898006470586392,[0, 9, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t12776 : CornerProof.Search := .done
theorem check12776 : FifthStrict.CornerKernel.rawCheck f12776 t12776 c12776.box = true := by decide +kernel
theorem area12776 : StrictCut c12776 := physical c12776 f12776 t12776 check12776
def c12790 : Cut := ⟨12790,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f12790 : AnnotatedLeaf := [⟨⟨545485714642309,[6, 2, 1, 11, 5, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨10602212041111442,[6, 2, 1, 5, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨35216295548545841,[6, 2, 7, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4492115448320701,[6, 2, 1, 8, 5, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨14860538715246313,[6, 2, 7, 1, 3, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6340946570061328,[6, 2, 7, 1, 12, 0, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t12790 : CornerProof.Search := .done
theorem check12790 : FifthStrict.CornerKernel.rawCheck f12790 t12790 c12790.box = true := by decide +kernel
theorem area12790 : StrictCut c12790 := physical c12790 f12790 t12790 check12790
def c12854 : Cut := ⟨12854,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-8072702332061615,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f12854 : AnnotatedLeaf := [⟨⟨12297525395502986,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨17594999461117616,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13244147449531126,[6, 2, 7, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8907130640115106,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨344431264276029,[0, 9, 6, 2, 7, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19669359827385070,[6, 2, 7, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t12854 : CornerProof.Search := .done
theorem check12854 : FifthStrict.CornerKernel.rawCheck f12854 t12854 c12854.box = true := by decide +kernel
theorem area12854 : StrictCut c12854 := physical c12854 f12854 t12854 check12854
def c12914 : Cut := ⟨12914,[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(0,7074237752028440),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-4079545190056918,0),(-2152720621883098,0)]⟩
def f12914 : AnnotatedLeaf := [⟨⟨4403201997770233,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3089234292504408,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2023183117426678,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30778385785628141,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨11948957520926021,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19814631323672453,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t12914 : CornerProof.Search := .done
theorem check12914 : FifthStrict.CornerKernel.rawCheck f12914 t12914 c12914.box = true := by decide +kernel
theorem area12914 : StrictCut c12914 := physical c12914 f12914 t12914 check12914
def c12918 : Cut := ⟨12918,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6996342021120067,-6727251943384680),(-18697915454427540,-18357953355256130),(-8610882487532389,-8341792409797002),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f12918 : AnnotatedLeaf := [⟨⟨9929968505830352,[6, 2, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7280230199374821,[4, 0, 6, 2, 10, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23452296157120017,[4, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5175642034801015,[4, 9, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10885130176430359,[4, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15334326964371369,[2, 7, 10, 1, 11, 3, 5, 4, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t12918 : CornerProof.Search := .done
theorem check12918 : FifthStrict.CornerKernel.rawCheck f12918 t12918 c12918.box = true := by decide +kernel
theorem area12918 : StrictCut c12918 := physical c12918 f12918 t12918 check12918
def c13009 : Cut := ⟨13009,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f13009 : AnnotatedLeaf := [⟨⟨2720574310751472,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8754875321813567,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5258807023905155,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25084131982763213,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨15231653410997745,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15007551987696780,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13009 : CornerProof.Search := .done
theorem check13009 : FifthStrict.CornerKernel.rawCheck f13009 t13009 c13009.box = true := by decide +kernel
theorem area13009 : StrictCut c13009 := physical c13009 f13009 t13009 check13009
def c13014 : Cut := ⟨13014,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f13014 : AnnotatedLeaf := [⟨⟨2720574310751472,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨8754875321813567,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5258807023905155,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25084131982763213,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨15231653410997745,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15007551987696780,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13014 : CornerProof.Search := .done
theorem check13014 : FifthStrict.CornerKernel.rawCheck f13014 t13014 c13014.box = true := by decide +kernel
theorem area13014 : StrictCut c13014 := physical c13014 f13014 t13014 check13014
def c13025 : Cut := ⟨13025,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8256939909073729,-6458161865649292),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f13025 : AnnotatedLeaf := [⟨⟨21444632734247297,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3444357891484992,[12, 0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15531745964805829,[0, 6, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨1124570443108053,[0, 6, 2, 7, 1, 4, 12]⟩,.terminal⟩,⟨⟨9506472839553236,[0, 6, 2, 10, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨21005814164728526,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩]
def t13025 : CornerProof.Search := .done
theorem check13025 : FifthStrict.CornerKernel.rawCheck f13025 t13025 c13025.box = true := by decide +kernel
theorem area13025 : StrictCut c13025 := physical c13025 f13025 t13025 check13025
def c13030 : Cut := ⟨13030,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8486869206465294,-6458161865649292),(-12238635570170754,-11898673470999344),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f13030 : AnnotatedLeaf := [⟨⟨15806290081559403,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15681374063079116,[0, 6, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨24538921575648801,[0, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10079684082022714,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3163182314358739,[0, 6, 2, 1, 11, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2788141921259160,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t13030 : CornerProof.Search := .done
theorem check13030 : FifthStrict.CornerKernel.rawCheck f13030 t13030 c13030.box = true := by decide +kernel
theorem area13030 : StrictCut c13030 := physical c13030 f13030 t13030 check13030
def c13068 : Cut := ⟨13068,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-8072702332061615),(-10878787173485114,-9518938776799475),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f13068 : AnnotatedLeaf := [⟨⟨105310084016204,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30698101808424467,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10471917139284090,[0, 9, 6, 2, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6857696220604470,[0, 6, 2, 7, 1, 3, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15449880627175145,[0, 6, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨8474688158423557,[0, 6, 2, 7, 1, 3, 5, 12]⟩,.terminal⟩]
def t13068 : CornerProof.Search := .done
theorem check13068 : FifthStrict.CornerKernel.rawCheck f13068 t13068 c13068.box = true := by decide +kernel
theorem area13068 : StrictCut c13068 := physical c13068 f13068 t13068 check13068
def c13071 : Cut := ⟨13071,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8610882487532389,-8072702332061615),(-10878787173485114,-9518938776799475),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f13071 : AnnotatedLeaf := [⟨⟨105310084016204,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30698101808424467,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10471917139284090,[0, 9, 6, 2, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6857696220604470,[0, 6, 2, 7, 1, 3, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15449880627175145,[0, 6, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨8474688158423557,[0, 6, 2, 7, 1, 3, 5, 12]⟩,.terminal⟩]
def t13071 : CornerProof.Search := .done
theorem check13071 : FifthStrict.CornerKernel.rawCheck f13071 t13071 c13071.box = true := by decide +kernel
theorem area13071 : StrictCut c13071 := physical c13071 f13071 t13071 check13071
def c13117 : Cut := ⟨13117,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f13117 : AnnotatedLeaf := [⟨⟨19240086438679310,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8518753250675195,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5675383143965493,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15827717143528811,[0, 9, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2954843492916753,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19840810568162372,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13117 : CornerProof.Search := .done
theorem check13117 : FifthStrict.CornerKernel.rawCheck f13117 t13117 c13117.box = true := by decide +kernel
theorem area13117 : StrictCut c13117 := physical c13117 f13117 t13117 check13117
def c13207 : Cut := ⟨13207,[(16506554754733027,18864634005409174),(0,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]⟩
def f13207 : AnnotatedLeaf := [⟨⟨4242818222573246,[4, 9, 6, 1]⟩,.terminal⟩,⟨⟨17029877691812001,[4, 0, 9, 6, 1]⟩,.terminal⟩,⟨⟨4542006180877523,[5, 1, 4, 8, 12]⟩,.terminal⟩,⟨⟨23431697508510255,[2, 1, 11, 4, 8, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨10640879298993699,[2, 1, 7, 4, 12]⟩,.terminal⟩,⟨⟨12170315135161210,[4, 0, 2, 10, 1, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t13207 : CornerProof.Search := .done
theorem check13207 : FifthStrict.CornerKernel.rawCheck f13207 t13207 c13207.box = true := by decide +kernel
theorem area13207 : StrictCut c13207 := physical c13207 f13207 t13207 check13207
def c13227 : Cut := ⟨13227,[(62489100142917890,63668139768255964),(86659412462348393,88427971900355503),(5305678314021330,6189958033024885),(16318180760227669,16998104958570488),(-7498027166938451,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(4079545190056917,4419507289228326),(-2152720621883098,-1614540466412324)]⟩
def f13227 : AnnotatedLeaf := [⟨⟨26803288546503561,[0, 2, 10, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13374267611692935,[0, 8, 5, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨3375938200584020,[5, 10, 1, 11, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨11279243433298413,[0, 9, 8, 5, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12203221460457728,[0, 9, 8, 5, 10, 1, 11, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨5021634785391274,[0, 9, 2, 10, 3, 7]⟩,(.rotate 3 .terminal)⟩]
def t13227 : CornerProof.Search := .done
theorem check13227 : FifthStrict.CornerKernel.rawCheck f13227 t13227 c13227.box = true := by decide +kernel
theorem area13227 : StrictCut c13227 := physical c13227 f13227 t13227 check13227
def cuts : List Cut := [c12661,c12662,c12664,c12752,c12776,c12790,c12854,c12914,c12918,c13009,c13014,c13025,c13030,c13068,c13071,c13117,c13207,c13227]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12661
  · exact area12662
  · exact area12664
  · exact area12752
  · exact area12776
  · exact area12790
  · exact area12854
  · exact area12914
  · exact area12918
  · exact area13009
  · exact area13014
  · exact area13025
  · exact area13030
  · exact area13068
  · exact area13071
  · exact area13117
  · exact area13207
  · exact area13227
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0723
