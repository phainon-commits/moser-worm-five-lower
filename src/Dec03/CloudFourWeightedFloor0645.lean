import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0645
def c17760 : Cut := ⟨17760,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f17760 : AnnotatedLeaf := [⟨⟨4409291940921056,[6, 2, 10, 1, 3, 8, 12, 0]⟩,.terminal⟩,⟨⟨16157479699286654,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨25966906731108794,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨1792380552260587,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23731535114350843,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t17760 : CornerProof.Search := .done
def c17761 : Cut := ⟨17761,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f17761 : AnnotatedLeaf := [⟨⟨4409291940921056,[6, 2, 10, 1, 3, 8, 12, 0]⟩,.terminal⟩,⟨⟨16157479699286654,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨25966906731108794,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1792380552260587,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23731535114350843,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t17761 : CornerProof.Search := .done
def c17767 : Cut := ⟨17767,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f17767 : AnnotatedLeaf := [⟨⟨4409614258948480,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨14056786982299430,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11190480078716326,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29184978442452856,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13215734275510843,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17767 : CornerProof.Search := .done
def c17768 : Cut := ⟨17768,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f17768 : AnnotatedLeaf := [⟨⟨7417697793450532,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5316225829483902,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12816617422255519,[0, 9, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29725722118889123,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16781330873848857,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17768 : CornerProof.Search := .done
def c17850 : Cut := ⟨17850,[(69563337894946331,70152857707615368),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f17850 : AnnotatedLeaf := [⟨⟨4508939095088706,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13101190803452212,[2, 7, 10, 1, 8, 5, 12, 0, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨29087976671086818,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17536541801205625,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨7822945667094573,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t17850 : CornerProof.Search := .done
def c17863 : Cut := ⟨17863,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f17863 : AnnotatedLeaf := [⟨⟨14675687669229935,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15551613803326534,[0, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16647383982335243,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2019586943120201,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨23163321639916021,[0, 9, 6, 2, 7, 10, 1, 8, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 6 true (.side 12 true) .terminal .terminal))⟩]
def t17863 : CornerProof.Search := .done
def c17929 : Cut := ⟨17929,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,10611356628042660),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(3399620991714097,4079545190056917),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,-1076360310941549)]⟩
def f17929 : AnnotatedLeaf := [⟨⟨6417075634335181,[0, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨30347923302505566,[0, 2, 7, 1, 8, 3, 5, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15228855414621253,[0, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3976294908395084,[0, 9, 2, 7, 1, 8, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16087444778070850,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩]
def t17929 : CornerProof.Search := .done
def c17935 : Cut := ⟨17935,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f17935 : AnnotatedLeaf := [⟨⟨4751715396806105,[9, 5, 6, 10, 1, 12]⟩,.terminal⟩,⟨⟨13012959954490065,[5, 1, 11, 4, 9]⟩,.terminal⟩,⟨⟨1155564793328940,[0, 5, 6, 10, 1, 12]⟩,.terminal⟩,⟨⟨18348875953890396,[5, 6, 1, 11, 4, 9]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34788477939412428,[0, 5, 10, 1, 4]⟩,.terminal⟩]
def t17935 : CornerProof.Search := .done
def c17946 : Cut := ⟨17946,[(58951981266903670,61310060517579817),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f17946 : AnnotatedLeaf := [⟨⟨15192029732669823,[5, 6, 10, 1, 4, 0, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4517822715569672,[0, 9, 2, 1, 11, 7, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5830271951156335,[5, 6, 10, 1, 7, 4, 0, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13271589719529342,[0, 5, 6, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨33245879919002761,[0, 9, 2, 10, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t17946 : CornerProof.Search := .done
def c17947 : Cut := ⟨17947,[(58951981266903670,61310060517579817),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f17947 : AnnotatedLeaf := [⟨⟨15192029732669823,[5, 6, 10, 1, 4, 0, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4517822715569672,[0, 9, 2, 1, 11, 7, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5830271951156335,[5, 6, 10, 1, 7, 4, 0, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13271589719529342,[0, 5, 6, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨33245879919002761,[0, 9, 2, 10, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t17947 : CornerProof.Search := .done
def c17949 : Cut := ⟨17949,[(58951981266903670,61310060517579817),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f17949 : AnnotatedLeaf := [⟨⟨15192029732669823,[5, 6, 10, 1, 4, 0, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4517822715569672,[0, 9, 2, 1, 11, 7, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5830271951156335,[5, 6, 10, 1, 7, 4, 0, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13271589719529342,[0, 5, 6, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨33245879919002761,[0, 9, 2, 10, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t17949 : CornerProof.Search := .done
def c17950 : Cut := ⟨17950,[(58951981266903670,61310060517579817),(35371188760142201,38908307636156421),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f17950 : AnnotatedLeaf := [⟨⟨15192029732669823,[5, 6, 10, 1, 4, 0, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4517822715569672,[0, 9, 2, 1, 11, 7, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5830271951156335,[5, 6, 10, 1, 7, 4, 0, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13271589719529342,[0, 5, 6, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨33245879919002761,[0, 9, 2, 10, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t17950 : CornerProof.Search := .done
def c17954 : Cut := ⟨17954,[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f17954 : AnnotatedLeaf := [⟨⟨15515828874644332,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10006061253000717,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1171354052163177,[0, 9, 5, 3, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18695558134593424,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨26668791723526284,[0, 9, 5, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩]
def t17954 : CornerProof.Search := .done
def c17955 : Cut := ⟨17955,[(58951981266903670,61310060517579817),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f17955 : AnnotatedLeaf := [⟨⟨15515828874644332,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10006061253000717,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1171354052163177,[0, 9, 5, 3, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18695558134593424,[0, 9, 5, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨26668791723526284,[0, 9, 5, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩]
def t17955 : CornerProof.Search := .done
def c17960 : Cut := ⟨17960,[(60720540704910780,61310060517579817),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-2690900777353873,-2152720621883098)]⟩
def f17960 : AnnotatedLeaf := [⟨⟨15192029732669823,[5, 6, 10, 1, 4, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨4517822715569672,[0, 9, 2, 1, 11, 7, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5830271951156335,[5, 6, 10, 1, 7, 4, 0, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13271589719529342,[0, 5, 6, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨33245879919002761,[0, 9, 2, 10, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t17960 : CornerProof.Search := .done
def c17967 : Cut := ⟨17967,[(70742377520284405,75458536021636699),(86659412462348393,87543692181351948),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(5439393586742556,6799241983428195),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f17967 : AnnotatedLeaf := [⟨⟨2502545036784895,[0, 9, 8, 5, 10, 1, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨7520292891438576,[0, 8, 5, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20053451303189199,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27861926580421857,[0, 9, 8, 5, 10, 11, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨14119378226093407,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t17967 : CornerProof.Search := .done
def c17969 : Cut := ⟨17969,[(70742377520284405,75458536021636699),(86659412462348393,88427971900355503),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(6799241983428195,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f17969 : AnnotatedLeaf := [⟨⟨2502545036784895,[0, 9, 8, 5, 10, 1, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨7520292891438576,[0, 8, 5, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20053451303189199,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27861926580421857,[0, 9, 8, 5, 10, 11, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨14119378226093407,[0, 9, 5, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t17969 : CornerProof.Search := .done
def c17971 : Cut := ⟨17971,[(70742377520284405,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-9687242798473938,-8610882487532389),(5439393586742556,6799241983428195),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f17971 : AnnotatedLeaf := [⟨⟨2502545036784895,[0, 9, 8, 5, 10, 1, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨7520292891438576,[0, 8, 5, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20053451303189199,[0, 9, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27861926580421857,[0, 9, 8, 5, 10, 11, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14119378226093407,[0, 9, 5, 1, 3, 7, 12]⟩,(.rotate 2 .terminal)⟩]
def t17971 : CornerProof.Search := .done
def cuts : List Cut := [c17760,c17761,c17767,c17768,c17850,c17863,c17929,c17935,c17946,c17947,c17949,c17950,c17954,c17955,c17960,c17967,c17969,c17971]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17760,t17760,c17760.box),(f17761,t17761,c17761.box),(f17767,t17767,c17767.box),(f17768,t17768,c17768.box),(f17850,t17850,c17850.box),(f17863,t17863,c17863.box),(f17929,t17929,c17929.box),(f17935,t17935,c17935.box),(f17946,t17946,c17946.box),(f17947,t17947,c17947.box),(f17949,t17949,c17949.box),(f17950,t17950,c17950.box),(f17954,t17954,c17954.box),(f17955,t17955,c17955.box),(f17960,t17960,c17960.box),(f17967,t17967,c17967.box),(f17969,t17969,c17969.box),(f17971,t17971,c17971.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17760 : FifthStrict.CornerKernel.rawCheck f17760 t17760 c17760.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17760 : StrictCut c17760 := physical c17760 f17760 t17760 check17760
theorem check17761 : FifthStrict.CornerKernel.rawCheck f17761 t17761 c17761.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17761 : StrictCut c17761 := physical c17761 f17761 t17761 check17761
theorem check17767 : FifthStrict.CornerKernel.rawCheck f17767 t17767 c17767.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17767 : StrictCut c17767 := physical c17767 f17767 t17767 check17767
theorem check17768 : FifthStrict.CornerKernel.rawCheck f17768 t17768 c17768.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17768 : StrictCut c17768 := physical c17768 f17768 t17768 check17768
theorem check17850 : FifthStrict.CornerKernel.rawCheck f17850 t17850 c17850.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17850 : StrictCut c17850 := physical c17850 f17850 t17850 check17850
theorem check17863 : FifthStrict.CornerKernel.rawCheck f17863 t17863 c17863.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17863 : StrictCut c17863 := physical c17863 f17863 t17863 check17863
theorem check17929 : FifthStrict.CornerKernel.rawCheck f17929 t17929 c17929.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17929 : StrictCut c17929 := physical c17929 f17929 t17929 check17929
theorem check17935 : FifthStrict.CornerKernel.rawCheck f17935 t17935 c17935.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17935 : StrictCut c17935 := physical c17935 f17935 t17935 check17935
theorem check17946 : FifthStrict.CornerKernel.rawCheck f17946 t17946 c17946.box = true := check_of_batch batchCheckOK 8 rfl
theorem area17946 : StrictCut c17946 := physical c17946 f17946 t17946 check17946
theorem check17947 : FifthStrict.CornerKernel.rawCheck f17947 t17947 c17947.box = true := check_of_batch batchCheckOK 9 rfl
theorem area17947 : StrictCut c17947 := physical c17947 f17947 t17947 check17947
theorem check17949 : FifthStrict.CornerKernel.rawCheck f17949 t17949 c17949.box = true := check_of_batch batchCheckOK 10 rfl
theorem area17949 : StrictCut c17949 := physical c17949 f17949 t17949 check17949
theorem check17950 : FifthStrict.CornerKernel.rawCheck f17950 t17950 c17950.box = true := check_of_batch batchCheckOK 11 rfl
theorem area17950 : StrictCut c17950 := physical c17950 f17950 t17950 check17950
theorem check17954 : FifthStrict.CornerKernel.rawCheck f17954 t17954 c17954.box = true := check_of_batch batchCheckOK 12 rfl
theorem area17954 : StrictCut c17954 := physical c17954 f17954 t17954 check17954
theorem check17955 : FifthStrict.CornerKernel.rawCheck f17955 t17955 c17955.box = true := check_of_batch batchCheckOK 13 rfl
theorem area17955 : StrictCut c17955 := physical c17955 f17955 t17955 check17955
theorem check17960 : FifthStrict.CornerKernel.rawCheck f17960 t17960 c17960.box = true := check_of_batch batchCheckOK 14 rfl
theorem area17960 : StrictCut c17960 := physical c17960 f17960 t17960 check17960
theorem check17967 : FifthStrict.CornerKernel.rawCheck f17967 t17967 c17967.box = true := check_of_batch batchCheckOK 15 rfl
theorem area17967 : StrictCut c17967 := physical c17967 f17967 t17967 check17967
theorem check17969 : FifthStrict.CornerKernel.rawCheck f17969 t17969 c17969.box = true := check_of_batch batchCheckOK 16 rfl
theorem area17969 : StrictCut c17969 := physical c17969 f17969 t17969 check17969
theorem check17971 : FifthStrict.CornerKernel.rawCheck f17971 t17971 c17971.box = true := check_of_batch batchCheckOK 17 rfl
theorem area17971 : StrictCut c17971 := physical c17971 f17971 t17971 check17971
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17760
  · exact area17761
  · exact area17767
  · exact area17768
  · exact area17850
  · exact area17863
  · exact area17929
  · exact area17935
  · exact area17946
  · exact area17947
  · exact area17949
  · exact area17950
  · exact area17954
  · exact area17955
  · exact area17960
  · exact area17967
  · exact area17969
  · exact area17971
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0645
