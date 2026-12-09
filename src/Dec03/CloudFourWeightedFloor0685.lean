import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0685
def c30201 : Cut := ⟨30201,[(70742377520284405,75458536021636699),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f30201 : AnnotatedLeaf := [⟨⟨3590722937263852,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23142733225763266,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15214924375850712,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15253112594847805,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14856100904202299,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30201 : CornerProof.Search := .done
def c30205 : Cut := ⟨30205,[(70742377520284405,73100456770960552),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-2719696793371279,0),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f30205 : AnnotatedLeaf := [⟨⟨3487258323775811,[0, 9, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6047749990576272,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25293457301124218,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal)))⟩,⟨⟨15572701226518425,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨21656427195933208,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30205 : CornerProof.Search := .done
def c30210 : Cut := ⟨30210,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,10611356628042660),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,0)]⟩
def f30210 : AnnotatedLeaf := [⟨⟨14638438187216593,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨29161347226545711,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1640351352481520,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11774038071686921,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14843419199997188,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t30210 : CornerProof.Search := .done
def c30223 : Cut := ⟨30223,[(66026219018932111,68384298269608258),(339563412097365133,340447691816368688),(0,7074237752028440),(3399620991714097,3739583090885507),(-7534522176590841,-6458161865649292),(-1699810495857050,-1359848396685640),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-3229080932824647,-1076360310941549)]⟩
def f30223 : AnnotatedLeaf := [⟨⟨11336969864083078,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12333264749499964,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3349725164432222,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨35628886703111985,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9408747556800684,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.rotate 2 .terminal)⟩]
def t30223 : CornerProof.Search := .done
def c30250 : Cut := ⟨30250,[(70742377520284405,75458536021636699),(350174768725407793,351943328163414903),(0,7074237752028440),(1359848396685639,2039772595028458),(-10763603109415486,-8610882487532389),(-3399620991714099,-2719696793371279),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30250 : AnnotatedLeaf := [⟨⟨9154106971970300,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨8963516797277212,[6, 2, 10, 1, 3, 8, 12, 0]⟩,.terminal⟩,⟨⟨31494044114938752,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12072371006652716,[0, 9, 6, 2, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10373555147088954,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t30250 : CornerProof.Search := .done
def c30255 : Cut := ⟨30255,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(0,7074237752028440),(0,679924198342819),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f30255 : AnnotatedLeaf := [⟨⟨4625904067220885,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15195028424640740,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨15413913382755402,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16136405911743395,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20686342251567511,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t30255 : CornerProof.Search := .done
def c30257 : Cut := ⟨30257,[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(3537118876014220,14148475504056880),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(-1359848396685640,-679924198342820),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]⟩
def f30257 : AnnotatedLeaf := [⟨⟨2202314981555641,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1369198049656045,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11863003475762691,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨43947250919672954,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12675826611280603,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t30257 : CornerProof.Search := .done
def c30267 : Cut := ⟨30267,[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(7074237752028440,14148475504056880),(0,1359848396685639),(-9687242798473938,-8610882487532389),(-3399620991714099,-2719696793371279),(-11839963420357035,-10763603109415486),(0,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f30267 : AnnotatedLeaf := [⟨⟨928353796614862,[6, 2, 10, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12745372349647963,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20801486375043699,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15383529994585020,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22198851522036389,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30267 : CornerProof.Search := .done
def c30271 : Cut := ⟨30271,[(61310060517579817,66026219018932111),(343100530973379353,346637649849393573),(0,14148475504056880),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f30271 : AnnotatedLeaf := [⟨⟨151745582881314,[0, 9, 6, 2, 1, 4, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34179704544329765,[0, 6, 2, 7, 1, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨7020684013134800,[0, 6, 2, 1, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨117919514454495,[0, 6, 2, 7, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨30587540383127560,[0, 6, 2, 7, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t30271 : CornerProof.Search := .done
def c30278 : Cut := ⟨30278,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30278 : AnnotatedLeaf := [⟨⟨18274676231696908,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨236864480529745,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3824086859875234,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨37166961920945381,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12555004544880666,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30278 : CornerProof.Search := .done
def c30285 : Cut := ⟨30285,[(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f30285 : AnnotatedLeaf := [⟨⟨13085338204821462,[0, 6, 2, 7, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨1734815399500730,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21106066042821865,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨12616256526231854,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨23515117864552023,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t30285 : CornerProof.Search := .done
def c30301 : Cut := ⟨30301,[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(2719696793371278,3399620991714097),(-8610882487532389,-8072702332061615),(-2039772595028460,-1359848396685640),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f30301 : AnnotatedLeaf := [⟨⟨3833642201247821,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5108258245603217,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8360280010526530,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5114605150543672,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨49640808430006693,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩]
def t30301 : CornerProof.Search := .done
def c30305 : Cut := ⟨30305,[(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,7074237752028440),(0,1359848396685639),(-8610882487532389,-8072702332061615),(-1359848396685640,-679924198342820),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f30305 : AnnotatedLeaf := [⟨⟨16008248510249179,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8329415797445046,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6817139468491351,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨19062126014856621,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨21840664246885737,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t30305 : CornerProof.Search := .done
def c30317 : Cut := ⟨30317,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(0,679924198342819),(-8610882487532389,-8072702332061615),(-3399620991714099,-2719696793371279),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f30317 : AnnotatedLeaf := [⟨⟨1472617487992500,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1742752761399542,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15084597639651393,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨37700019827986395,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16057606320898103,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t30317 : CornerProof.Search := .done
def c30338 : Cut := ⟨30338,[(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(0,679924198342819),(-8610882487532389,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f30338 : AnnotatedLeaf := [⟨⟨15861824957148318,[0, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18679796635457096,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9958443371081100,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15907336245312297,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11650192828929123,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t30338 : CornerProof.Search := .done
def c30373 : Cut := ⟨30373,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,10611356628042660),(3399620991714097,4079545190056917),(-8610882487532389,-8072702332061615),(-1359848396685640,-679924198342820),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f30373 : AnnotatedLeaf := [⟨⟨20598459492155819,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24060145797299410,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15093083126840702,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9258776382763807,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3047129238868196,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30373 : CornerProof.Search := .done
def c30397 : Cut := ⟨30397,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,10611356628042660),(14958332363542030,15638256561884849),(-10493327323970205,-8610882487532389),(13598483966856391,14278408165199210),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-161923501866389)]⟩
def f30397 : AnnotatedLeaf := [⟨⟨18037182526218841,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8486889085874358,[0, 9, 2, 7, 10, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14009727450660224,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨3728995836001304,[0, 9, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27794799139173205,[0, 2, 7, 10, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t30397 : CornerProof.Search := .done
def c30475 : Cut := ⟨30475,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(13598483966856391,19037877553598947),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195)]⟩
def f30475 : AnnotatedLeaf := [⟨⟨15112623864419719,[0, 2, 7, 12, 3, 1, 8, 4, 10]⟩,(.cut 2 7 true (.side 12 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨25964512381247927,[0, 6, 2, 7, 12, 3, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨7180584144941188,[0, 2, 7, 12, 3, 1, 4, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15425728882634399,[0, 11, 2, 12, 3, 1, 8, 5]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩,⟨⟨8374144764684700,[0, 6, 2, 7, 12, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t30475 : CornerProof.Search := .done
def cuts : List Cut := [c30201,c30205,c30210,c30223,c30250,c30255,c30257,c30267,c30271,c30278,c30285,c30301,c30305,c30317,c30338,c30373,c30397,c30475]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30201,t30201,c30201.box),(f30205,t30205,c30205.box),(f30210,t30210,c30210.box),(f30223,t30223,c30223.box),(f30250,t30250,c30250.box),(f30255,t30255,c30255.box),(f30257,t30257,c30257.box),(f30267,t30267,c30267.box),(f30271,t30271,c30271.box),(f30278,t30278,c30278.box),(f30285,t30285,c30285.box),(f30301,t30301,c30301.box),(f30305,t30305,c30305.box),(f30317,t30317,c30317.box),(f30338,t30338,c30338.box),(f30373,t30373,c30373.box),(f30397,t30397,c30397.box),(f30475,t30475,c30475.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30201 : FifthStrict.CornerKernel.rawCheck f30201 t30201 c30201.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30201 : StrictCut c30201 := physical c30201 f30201 t30201 check30201
theorem check30205 : FifthStrict.CornerKernel.rawCheck f30205 t30205 c30205.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30205 : StrictCut c30205 := physical c30205 f30205 t30205 check30205
theorem check30210 : FifthStrict.CornerKernel.rawCheck f30210 t30210 c30210.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30210 : StrictCut c30210 := physical c30210 f30210 t30210 check30210
theorem check30223 : FifthStrict.CornerKernel.rawCheck f30223 t30223 c30223.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30223 : StrictCut c30223 := physical c30223 f30223 t30223 check30223
theorem check30250 : FifthStrict.CornerKernel.rawCheck f30250 t30250 c30250.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30250 : StrictCut c30250 := physical c30250 f30250 t30250 check30250
theorem check30255 : FifthStrict.CornerKernel.rawCheck f30255 t30255 c30255.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30255 : StrictCut c30255 := physical c30255 f30255 t30255 check30255
theorem check30257 : FifthStrict.CornerKernel.rawCheck f30257 t30257 c30257.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30257 : StrictCut c30257 := physical c30257 f30257 t30257 check30257
theorem check30267 : FifthStrict.CornerKernel.rawCheck f30267 t30267 c30267.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30267 : StrictCut c30267 := physical c30267 f30267 t30267 check30267
theorem check30271 : FifthStrict.CornerKernel.rawCheck f30271 t30271 c30271.box = true := check_of_batch batchCheckOK 8 rfl
theorem area30271 : StrictCut c30271 := physical c30271 f30271 t30271 check30271
theorem check30278 : FifthStrict.CornerKernel.rawCheck f30278 t30278 c30278.box = true := check_of_batch batchCheckOK 9 rfl
theorem area30278 : StrictCut c30278 := physical c30278 f30278 t30278 check30278
theorem check30285 : FifthStrict.CornerKernel.rawCheck f30285 t30285 c30285.box = true := check_of_batch batchCheckOK 10 rfl
theorem area30285 : StrictCut c30285 := physical c30285 f30285 t30285 check30285
theorem check30301 : FifthStrict.CornerKernel.rawCheck f30301 t30301 c30301.box = true := check_of_batch batchCheckOK 11 rfl
theorem area30301 : StrictCut c30301 := physical c30301 f30301 t30301 check30301
theorem check30305 : FifthStrict.CornerKernel.rawCheck f30305 t30305 c30305.box = true := check_of_batch batchCheckOK 12 rfl
theorem area30305 : StrictCut c30305 := physical c30305 f30305 t30305 check30305
theorem check30317 : FifthStrict.CornerKernel.rawCheck f30317 t30317 c30317.box = true := check_of_batch batchCheckOK 13 rfl
theorem area30317 : StrictCut c30317 := physical c30317 f30317 t30317 check30317
theorem check30338 : FifthStrict.CornerKernel.rawCheck f30338 t30338 c30338.box = true := check_of_batch batchCheckOK 14 rfl
theorem area30338 : StrictCut c30338 := physical c30338 f30338 t30338 check30338
theorem check30373 : FifthStrict.CornerKernel.rawCheck f30373 t30373 c30373.box = true := check_of_batch batchCheckOK 15 rfl
theorem area30373 : StrictCut c30373 := physical c30373 f30373 t30373 check30373
theorem check30397 : FifthStrict.CornerKernel.rawCheck f30397 t30397 c30397.box = true := check_of_batch batchCheckOK 16 rfl
theorem area30397 : StrictCut c30397 := physical c30397 f30397 t30397 check30397
theorem check30475 : FifthStrict.CornerKernel.rawCheck f30475 t30475 c30475.box = true := check_of_batch batchCheckOK 17 rfl
theorem area30475 : StrictCut c30475 := physical c30475 f30475 t30475 check30475
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30201
  · exact area30205
  · exact area30210
  · exact area30223
  · exact area30250
  · exact area30255
  · exact area30257
  · exact area30267
  · exact area30271
  · exact area30278
  · exact area30285
  · exact area30301
  · exact area30305
  · exact area30317
  · exact area30338
  · exact area30373
  · exact area30397
  · exact area30475
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0685
