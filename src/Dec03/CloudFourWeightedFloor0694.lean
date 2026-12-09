import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0694
def c31844 : Cut := ⟨31844,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(1359848396685639,4079545190056917),(-6458161865649292,-5381801554707744),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f31844 : AnnotatedLeaf := [⟨⟨4676578709717342,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨4557535385026231,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨34469935167234375,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23264855643505212,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5088689132444773,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩]
def t31844 : CornerProof.Search := .done
def c31847 : Cut := ⟨31847,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f31847 : AnnotatedLeaf := [⟨⟨4676578709717342,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨4557535385026231,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨34469935167234375,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨23264855643505212,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨5088689132444773,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t31847 : CornerProof.Search := .done
def c31855 : Cut := ⟨31855,[(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2690900777353873,-1076360310941549)]⟩
def f31855 : AnnotatedLeaf := [⟨⟨8498467380628856,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8548741171355583,[0, 6, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28240966458595957,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9498619940403862,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨17270799086943676,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t31855 : CornerProof.Search := .done
def c31856 : Cut := ⟨31856,[(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2690900777353873,-1614540466412324)]⟩
def f31856 : AnnotatedLeaf := [⟨⟨8498467380628856,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8548741171355583,[0, 6, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28240966458595957,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9498619940403862,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨17270799086943676,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t31856 : CornerProof.Search := .done
def c31861 : Cut := ⟨31861,[(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-5381801554707744),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f31861 : AnnotatedLeaf := [⟨⟨4188873101619158,[0, 6, 2, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19026685659177256,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4348079383831178,[6, 2, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨2251336773837297,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨42242619119463044,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t31861 : CornerProof.Search := .done
def c31862 : Cut := ⟨31862,[(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2690900777353873,-1076360310941549)]⟩
def f31862 : AnnotatedLeaf := [⟨⟨11005341349433173,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7885413043884399,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5277477362693165,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34388031191201541,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13501331090715656,[6, 2, 7, 1, 11, 5, 12, 0]⟩,.terminal⟩]
def t31862 : CornerProof.Search := .done
def c31863 : Cut := ⟨31863,[(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2690900777353873,-1076360310941549)]⟩
def f31863 : AnnotatedLeaf := [⟨⟨11005341349433173,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨7885413043884399,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5277477362693165,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34388031191201541,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13501331090715656,[6, 2, 7, 1, 11, 5, 12, 0]⟩,.terminal⟩]
def t31863 : CornerProof.Search := .done
def c31864 : Cut := ⟨31864,[(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(4421398595017775,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1614540466412324)]⟩
def f31864 : AnnotatedLeaf := [⟨⟨7142911123417971,[6, 2, 7, 1, 11, 3, 4, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11817992543713718,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4832679304634441,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27294456138601714,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20969554927560088,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31864 : CornerProof.Search := .done
def c31866 : Cut := ⟨31866,[(69563337894946331,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(0,1359848396685639),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f31866 : AnnotatedLeaf := [⟨⟨10033707528053716,[6, 2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2901818759422439,[0, 6, 2, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2198573967445974,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨41352760464953257,[0, 9, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 6 true (.side 4 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) .terminal))⟩,⟨⟨15570733318052548,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t31866 : CornerProof.Search := .done
def c31867 : Cut := ⟨31867,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2690900777353873,-1076360310941549)]⟩
def f31867 : AnnotatedLeaf := [⟨⟨11005341349433173,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨7885413043884399,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5277477362693165,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34388031191201541,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13501331090715656,[6, 2, 7, 1, 11, 5, 12, 0]⟩,.terminal⟩]
def t31867 : CornerProof.Search := .done
def c31876 : Cut := ⟨31876,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-9687242798473938,-9149062643003164),(-2039772595028460,-1359848396685640),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f31876 : AnnotatedLeaf := [⟨⟨14301039109901358,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨783090515676290,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨13939119827478375,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨32236955676427285,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10797388908444625,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t31876 : CornerProof.Search := .done
def c31877 : Cut := ⟨31877,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-9687242798473938,-9149062643003164),(-679924198342820,0),(-11301783264886261,-10763603109415486),(679924198342819,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f31877 : AnnotatedLeaf := [⟨⟨14301039109901358,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨783090515676290,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨13939119827478375,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨32236955676427285,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10797388908444625,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t31877 : CornerProof.Search := .done
def c31878 : Cut := ⟨31878,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(2719696793371278,3059658892542687),(-9687242798473938,-9149062643003164),(-1699810495857050,-1359848396685640),(-11301783264886261,-10763603109415486),(0,2039772595028458),(-3229080932824647,-2152720621883098)]⟩
def f31878 : AnnotatedLeaf := [⟨⟨611650798927785,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10864374717928805,[6, 2, 7, 10, 1, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13188004783942791,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13068935086172262,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34324628650956291,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t31878 : CornerProof.Search := .done
def c31884 : Cut := ⟨31884,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(2719696793371278,3399620991714097),(-9687242798473938,-9149062643003164),(-2039772595028460,-1359848396685640),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f31884 : AnnotatedLeaf := [⟨⟨2920332087633371,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17570019776965666,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10024902892720719,[0, 9, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4909778417981690,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨36632560862626487,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31884 : CornerProof.Search := .done
def c31899 : Cut := ⟨31899,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(5305678314021330,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-3399620991714099,-2719696793371279),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-3229080932824647,-1215958208447166)]⟩
def f31899 : AnnotatedLeaf := [⟨⟨22318193786263957,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11916765238162355,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11727246199416193,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20230732480534357,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5864656333551072,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t31899 : CornerProof.Search := .done
def c31909 : Cut := ⟨31909,[(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,10611356628042660),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-3399620991714099,-2719696793371279),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31909 : AnnotatedLeaf := [⟨⟨7471612942634373,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31299854271832045,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13492751192993560,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4750819720912213,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15042555909555743,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31909 : CornerProof.Search := .done
def c31910 : Cut := ⟨31910,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,10611356628042660),(2719696793371278,3399620991714097),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-2152720621883098,0)]⟩
def f31910 : AnnotatedLeaf := [⟨⟨2891910191723877,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨987992192262759,[2, 10, 11, 4, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨57780860905545332,[0, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4035499589384466,[2, 7, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6361331159011499,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩]
def t31910 : CornerProof.Search := .done
def c31914 : Cut := ⟨31914,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(1359848396685639,2039772595028458),(-6458161865649292,-4305441243766195),(-3399620991714099,-2719696793371279),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31914 : AnnotatedLeaf := [⟨⟨20059790013623723,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11038723337946659,[0, 6, 2, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5258342762085112,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11595752751768469,[0, 9, 6, 2, 1, 11, 8, 4, 5]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨24104985172503971,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t31914 : CornerProof.Search := .done
def cuts : List Cut := [c31844,c31847,c31855,c31856,c31861,c31862,c31863,c31864,c31866,c31867,c31876,c31877,c31878,c31884,c31899,c31909,c31910,c31914]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31844,t31844,c31844.box),(f31847,t31847,c31847.box),(f31855,t31855,c31855.box),(f31856,t31856,c31856.box),(f31861,t31861,c31861.box),(f31862,t31862,c31862.box),(f31863,t31863,c31863.box),(f31864,t31864,c31864.box),(f31866,t31866,c31866.box),(f31867,t31867,c31867.box),(f31876,t31876,c31876.box),(f31877,t31877,c31877.box),(f31878,t31878,c31878.box),(f31884,t31884,c31884.box),(f31899,t31899,c31899.box),(f31909,t31909,c31909.box),(f31910,t31910,c31910.box),(f31914,t31914,c31914.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31844 : FifthStrict.CornerKernel.rawCheck f31844 t31844 c31844.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31844 : StrictCut c31844 := physical c31844 f31844 t31844 check31844
theorem check31847 : FifthStrict.CornerKernel.rawCheck f31847 t31847 c31847.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31847 : StrictCut c31847 := physical c31847 f31847 t31847 check31847
theorem check31855 : FifthStrict.CornerKernel.rawCheck f31855 t31855 c31855.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31855 : StrictCut c31855 := physical c31855 f31855 t31855 check31855
theorem check31856 : FifthStrict.CornerKernel.rawCheck f31856 t31856 c31856.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31856 : StrictCut c31856 := physical c31856 f31856 t31856 check31856
theorem check31861 : FifthStrict.CornerKernel.rawCheck f31861 t31861 c31861.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31861 : StrictCut c31861 := physical c31861 f31861 t31861 check31861
theorem check31862 : FifthStrict.CornerKernel.rawCheck f31862 t31862 c31862.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31862 : StrictCut c31862 := physical c31862 f31862 t31862 check31862
theorem check31863 : FifthStrict.CornerKernel.rawCheck f31863 t31863 c31863.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31863 : StrictCut c31863 := physical c31863 f31863 t31863 check31863
theorem check31864 : FifthStrict.CornerKernel.rawCheck f31864 t31864 c31864.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31864 : StrictCut c31864 := physical c31864 f31864 t31864 check31864
theorem check31866 : FifthStrict.CornerKernel.rawCheck f31866 t31866 c31866.box = true := check_of_batch batchCheckOK 8 rfl
theorem area31866 : StrictCut c31866 := physical c31866 f31866 t31866 check31866
theorem check31867 : FifthStrict.CornerKernel.rawCheck f31867 t31867 c31867.box = true := check_of_batch batchCheckOK 9 rfl
theorem area31867 : StrictCut c31867 := physical c31867 f31867 t31867 check31867
theorem check31876 : FifthStrict.CornerKernel.rawCheck f31876 t31876 c31876.box = true := check_of_batch batchCheckOK 10 rfl
theorem area31876 : StrictCut c31876 := physical c31876 f31876 t31876 check31876
theorem check31877 : FifthStrict.CornerKernel.rawCheck f31877 t31877 c31877.box = true := check_of_batch batchCheckOK 11 rfl
theorem area31877 : StrictCut c31877 := physical c31877 f31877 t31877 check31877
theorem check31878 : FifthStrict.CornerKernel.rawCheck f31878 t31878 c31878.box = true := check_of_batch batchCheckOK 12 rfl
theorem area31878 : StrictCut c31878 := physical c31878 f31878 t31878 check31878
theorem check31884 : FifthStrict.CornerKernel.rawCheck f31884 t31884 c31884.box = true := check_of_batch batchCheckOK 13 rfl
theorem area31884 : StrictCut c31884 := physical c31884 f31884 t31884 check31884
theorem check31899 : FifthStrict.CornerKernel.rawCheck f31899 t31899 c31899.box = true := check_of_batch batchCheckOK 14 rfl
theorem area31899 : StrictCut c31899 := physical c31899 f31899 t31899 check31899
theorem check31909 : FifthStrict.CornerKernel.rawCheck f31909 t31909 c31909.box = true := check_of_batch batchCheckOK 15 rfl
theorem area31909 : StrictCut c31909 := physical c31909 f31909 t31909 check31909
theorem check31910 : FifthStrict.CornerKernel.rawCheck f31910 t31910 c31910.box = true := check_of_batch batchCheckOK 16 rfl
theorem area31910 : StrictCut c31910 := physical c31910 f31910 t31910 check31910
theorem check31914 : FifthStrict.CornerKernel.rawCheck f31914 t31914 c31914.box = true := check_of_batch batchCheckOK 17 rfl
theorem area31914 : StrictCut c31914 := physical c31914 f31914 t31914 check31914
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31844
  · exact area31847
  · exact area31855
  · exact area31856
  · exact area31861
  · exact area31862
  · exact area31863
  · exact area31864
  · exact area31866
  · exact area31867
  · exact area31876
  · exact area31877
  · exact area31878
  · exact area31884
  · exact area31899
  · exact area31909
  · exact area31910
  · exact area31914
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0694
