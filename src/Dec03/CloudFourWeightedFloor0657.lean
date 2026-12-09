import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0657
def c20836 : Cut := ⟨20836,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8072702332061615,-7803612254326228),(-5439393586742557,-2719696793371279),(-9956332876209325,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]⟩
def f20836 : AnnotatedLeaf := [⟨⟨11617337664524371,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2613484332104936,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16187009421884035,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25365379689822273,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16274382929592318,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t20836 : CornerProof.Search := .done
def c20837 : Cut := ⟨20837,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f20837 : AnnotatedLeaf := [⟨⟨11617337664524371,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2613484332104936,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨16187009421884035,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨25365379689822273,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16274382929592318,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t20837 : CornerProof.Search := .done
def c20874 : Cut := ⟨20874,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(-1359848396685640,-679924198342820),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f20874 : AnnotatedLeaf := [⟨⟨17846146189131243,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3241224727090263,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14480328117341879,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22103310574274282,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14386584430090266,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t20874 : CornerProof.Search := .done
def c20882 : Cut := ⟨20882,[(67794778456939221,68384298269608258),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f20882 : AnnotatedLeaf := [⟨⟨3217240428972333,[2, 7, 10, 1, 8, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨462217832469525,[0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7577082418048589,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21916039228437983,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨38885014129999504,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20882 : CornerProof.Search := .done
def c20887 : Cut := ⟨20887,[(69563337894946331,70742377520284405),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(-1359848396685640,-679924198342820),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f20887 : AnnotatedLeaf := [⟨⟨17846146189131243,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3241224727090263,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14480328117341879,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22103310574274282,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14386584430090266,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t20887 : CornerProof.Search := .done
def c20890 : Cut := ⟨20890,[(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(0,2719696793371278),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-1076360310941549)]⟩
def f20890 : AnnotatedLeaf := [⟨⟨25087120330216034,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6780868335002769,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨14843552851990576,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25101546116412813,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨244506404305742,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t20890 : CornerProof.Search := .done
def c20891 : Cut := ⟨20891,[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f20891 : AnnotatedLeaf := [⟨⟨2432185045172721,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨19776069466274204,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1356481828506908,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨35152552933361772,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13340304764612328,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t20891 : CornerProof.Search := .done
def c20892 : Cut := ⟨20892,[(70742377520284405,71921417145622478),(343100530973379353,343984810692382908),(0,10611356628042660),(2719696793371278,3399620991714097),(-8610882487532389,-7534522176590841),(-2039772595028460,-1359848396685640),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f20892 : AnnotatedLeaf := [⟨⟨7173152693972284,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨8359126296388389,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨19593546735661073,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14244166342469192,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22687601969436995,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t20892 : CornerProof.Search := .done
def c20899 : Cut := ⟨20899,[(70742377520284405,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,10611356628042660),(4079545190056917,4759469388399736),(-9687242798473938,-9149062643003164),(-679924198342820,0),(-11839963420357035,-11301783264886261),(0,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f20899 : AnnotatedLeaf := [⟨⟨20329137409296767,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7906517568163121,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨920134043667901,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨35232922729487827,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7668882287312317,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t20899 : CornerProof.Search := .done
def c20910 : Cut := ⟨20910,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,10611356628042660),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-1359848396685640,-679924198342820),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f20910 : AnnotatedLeaf := [⟨⟨17284010630637748,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15933457195208640,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12590761468597324,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3414646891582849,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22834717851901373,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t20910 : CornerProof.Search := .done
def c20938 : Cut := ⟨20938,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,10611356628042660),(1359848396685639,2719696793371278),(-8610882487532389,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def f20938 : AnnotatedLeaf := [⟨⟨14479580663918923,[0, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4392188859212664,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36025193634858913,[0, 6, 2, 10, 1, 11, 3, 8, 4, 5]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14015398109090360,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3145232770847073,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t20938 : CornerProof.Search := .done
def c20943 : Cut := ⟨20943,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(0,10611356628042660),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-2039772595028460,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-3229080932824647,0)]⟩
def f20943 : AnnotatedLeaf := [⟨⟨783409657977194,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2089100827991822,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15904637184012418,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨27923534165999623,[0, 9, 6, 2, 10, 1, 11, 3, 8, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25356912201946877,[0, 9, 6, 2, 7, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t20943 : CornerProof.Search := .done
def c20945 : Cut := ⟨20945,[(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(3399620991714097,4079545190056917),(-8610882487532389,-8072702332061615),(-1359848396685640,-679924198342820),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f20945 : AnnotatedLeaf := [⟨⟨783409657977194,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2089100827991822,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15904637184012418,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨27923534165999623,[0, 9, 6, 2, 10, 1, 11, 3, 8, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25356912201946877,[0, 9, 6, 2, 7, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t20945 : CornerProof.Search := .done
def c20962 : Cut := ⟨20962,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,10611356628042660),(14958332363542030,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f20962 : AnnotatedLeaf := [⟨⟨8187300784064495,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨15258974624237978,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20206425395991266,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16944238754507399,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨11460654479126796,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t20962 : CornerProof.Search := .done
def c20970 : Cut := ⟨20970,[(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f20970 : AnnotatedLeaf := [⟨⟨13692002762357011,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2000459538974035,[2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11345370975577396,[2, 7, 11, 3, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10988493563371165,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34031267197648326,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t20970 : CornerProof.Search := .done
def c20972 : Cut := ⟨20972,[(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f20972 : AnnotatedLeaf := [⟨⟨5992774934201203,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1059028945306923,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16580545542015763,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1344679587248832,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨47080565029155213,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t20972 : CornerProof.Search := .done
def c20974 : Cut := ⟨20974,[(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f20974 : AnnotatedLeaf := [⟨⟨5992774934201203,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1059028945306923,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16580545542015763,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1344679587248832,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨47080565029155213,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t20974 : CornerProof.Search := .done
def c20985 : Cut := ⟨20985,[(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(14148475504056880,15032755223060435),(19037877553598947,21757574346970226),(-4305441243766195,-441614332548666),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]⟩
def f20985 : AnnotatedLeaf := [⟨⟨8452538230477050,[0, 2, 1, 11, 5]⟩,.terminal⟩,⟨⟨15638025959569530,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨22247723720501485,[0, 9, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨14190597646197486,[0, 9, 2, 10, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨11528708481182383,[0, 6, 2, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩]
def t20985 : CornerProof.Search := .done
def cuts : List Cut := [c20836,c20837,c20874,c20882,c20887,c20890,c20891,c20892,c20899,c20910,c20938,c20943,c20945,c20962,c20970,c20972,c20974,c20985]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20836,t20836,c20836.box),(f20837,t20837,c20837.box),(f20874,t20874,c20874.box),(f20882,t20882,c20882.box),(f20887,t20887,c20887.box),(f20890,t20890,c20890.box),(f20891,t20891,c20891.box),(f20892,t20892,c20892.box),(f20899,t20899,c20899.box),(f20910,t20910,c20910.box),(f20938,t20938,c20938.box),(f20943,t20943,c20943.box),(f20945,t20945,c20945.box),(f20962,t20962,c20962.box),(f20970,t20970,c20970.box),(f20972,t20972,c20972.box),(f20974,t20974,c20974.box),(f20985,t20985,c20985.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20836 : FifthStrict.CornerKernel.rawCheck f20836 t20836 c20836.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20836 : StrictCut c20836 := physical c20836 f20836 t20836 check20836
theorem check20837 : FifthStrict.CornerKernel.rawCheck f20837 t20837 c20837.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20837 : StrictCut c20837 := physical c20837 f20837 t20837 check20837
theorem check20874 : FifthStrict.CornerKernel.rawCheck f20874 t20874 c20874.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20874 : StrictCut c20874 := physical c20874 f20874 t20874 check20874
theorem check20882 : FifthStrict.CornerKernel.rawCheck f20882 t20882 c20882.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20882 : StrictCut c20882 := physical c20882 f20882 t20882 check20882
theorem check20887 : FifthStrict.CornerKernel.rawCheck f20887 t20887 c20887.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20887 : StrictCut c20887 := physical c20887 f20887 t20887 check20887
theorem check20890 : FifthStrict.CornerKernel.rawCheck f20890 t20890 c20890.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20890 : StrictCut c20890 := physical c20890 f20890 t20890 check20890
theorem check20891 : FifthStrict.CornerKernel.rawCheck f20891 t20891 c20891.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20891 : StrictCut c20891 := physical c20891 f20891 t20891 check20891
theorem check20892 : FifthStrict.CornerKernel.rawCheck f20892 t20892 c20892.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20892 : StrictCut c20892 := physical c20892 f20892 t20892 check20892
theorem check20899 : FifthStrict.CornerKernel.rawCheck f20899 t20899 c20899.box = true := check_of_batch batchCheckOK 8 rfl
theorem area20899 : StrictCut c20899 := physical c20899 f20899 t20899 check20899
theorem check20910 : FifthStrict.CornerKernel.rawCheck f20910 t20910 c20910.box = true := check_of_batch batchCheckOK 9 rfl
theorem area20910 : StrictCut c20910 := physical c20910 f20910 t20910 check20910
theorem check20938 : FifthStrict.CornerKernel.rawCheck f20938 t20938 c20938.box = true := check_of_batch batchCheckOK 10 rfl
theorem area20938 : StrictCut c20938 := physical c20938 f20938 t20938 check20938
theorem check20943 : FifthStrict.CornerKernel.rawCheck f20943 t20943 c20943.box = true := check_of_batch batchCheckOK 11 rfl
theorem area20943 : StrictCut c20943 := physical c20943 f20943 t20943 check20943
theorem check20945 : FifthStrict.CornerKernel.rawCheck f20945 t20945 c20945.box = true := check_of_batch batchCheckOK 12 rfl
theorem area20945 : StrictCut c20945 := physical c20945 f20945 t20945 check20945
theorem check20962 : FifthStrict.CornerKernel.rawCheck f20962 t20962 c20962.box = true := check_of_batch batchCheckOK 13 rfl
theorem area20962 : StrictCut c20962 := physical c20962 f20962 t20962 check20962
theorem check20970 : FifthStrict.CornerKernel.rawCheck f20970 t20970 c20970.box = true := check_of_batch batchCheckOK 14 rfl
theorem area20970 : StrictCut c20970 := physical c20970 f20970 t20970 check20970
theorem check20972 : FifthStrict.CornerKernel.rawCheck f20972 t20972 c20972.box = true := check_of_batch batchCheckOK 15 rfl
theorem area20972 : StrictCut c20972 := physical c20972 f20972 t20972 check20972
theorem check20974 : FifthStrict.CornerKernel.rawCheck f20974 t20974 c20974.box = true := check_of_batch batchCheckOK 16 rfl
theorem area20974 : StrictCut c20974 := physical c20974 f20974 t20974 check20974
theorem check20985 : FifthStrict.CornerKernel.rawCheck f20985 t20985 c20985.box = true := check_of_batch batchCheckOK 17 rfl
theorem area20985 : StrictCut c20985 := physical c20985 f20985 t20985 check20985
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20836
  · exact area20837
  · exact area20874
  · exact area20882
  · exact area20887
  · exact area20890
  · exact area20891
  · exact area20892
  · exact area20899
  · exact area20910
  · exact area20938
  · exact area20943
  · exact area20945
  · exact area20962
  · exact area20970
  · exact area20972
  · exact area20974
  · exact area20985
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0657
