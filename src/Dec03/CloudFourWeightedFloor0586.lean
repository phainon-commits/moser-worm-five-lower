import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0586
def c33810 : Cut := ⟨33810,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(0,5439393586742556),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(0,1076360310941548)]⟩
def f33810 : AnnotatedLeaf := [⟨⟨16656727873432156,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25385434399106939,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨776700159223540,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29238731606165299,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t33810 : CornerProof.Search := .done
def c33815 : Cut := ⟨33815,[(66026219018932111,68384298269608258),(346637649849393573,350174768725407793),(3537118876014220,14148475504056880),(2719696793371278,4079545190056917),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33815 : AnnotatedLeaf := [⟨⟨11909779879105194,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨43765436351317959,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1372806333677494,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15009571473827287,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t33815 : CornerProof.Search := .done
def c33821 : Cut := ⟨33821,[(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f33821 : AnnotatedLeaf := [⟨⟨12082074414308680,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨44907022475806699,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9329910774906921,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5738586372905634,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t33821 : CornerProof.Search := .done
def c33825 : Cut := ⟨33825,[(68384298269608258,69563337894946331),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(0,1359848396685639),(-7534522176590841,-6996342021120067),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f33825 : AnnotatedLeaf := [⟨⟨11625271554290646,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9974887552584014,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13461264388838324,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨36996170542214950,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩]
def t33825 : CornerProof.Search := .done
def c33829 : Cut := ⟨33829,[(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f33829 : AnnotatedLeaf := [⟨⟨3505288715583911,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17894670349417136,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨39269809320267007,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11387825652659880,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t33829 : CornerProof.Search := .done
def c33830 : Cut := ⟨33830,[(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f33830 : AnnotatedLeaf := [⟨⟨16525523965056016,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4125831998076729,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9117365083846630,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨42288872990948559,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33830 : CornerProof.Search := .done
def c33831 : Cut := ⟨33831,[(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f33831 : AnnotatedLeaf := [⟨⟨10660526079577990,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12446239863244855,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5951040472812862,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨42999787622292228,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33831 : CornerProof.Search := .done
def c33832 : Cut := ⟨33832,[(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f33832 : AnnotatedLeaf := [⟨⟨10660526079577990,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12446239863244855,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5951040472812862,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨42999787622292228,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33832 : CornerProof.Search := .done
def c33836 : Cut := ⟨33836,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f33836 : AnnotatedLeaf := [⟨⟨600262529135918,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨29174555340649825,[0, 9, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16854945793464079,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25427830374678113,[0, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t33836 : CornerProof.Search := .done
def c33839 : Cut := ⟨33839,[(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f33839 : AnnotatedLeaf := [⟨⟨11253671839245344,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨44716707804827094,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨842514466298725,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15244699927556771,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t33839 : CornerProof.Search := .done
def c33841 : Cut := ⟨33841,[(69563337894946331,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-8072702332061615),(-1359848396685640,-679924198342820),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f33841 : AnnotatedLeaf := [⟨⟨12082074414308680,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨44907022475806699,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9329910774906921,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5738586372905634,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t33841 : CornerProof.Search := .done
def c33843 : Cut := ⟨33843,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f33843 : AnnotatedLeaf := [⟨⟨5601230830067651,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17731142755718725,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨36065834442118440,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12659386010023117,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33843 : CornerProof.Search := .done
def c33844 : Cut := ⟨33844,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-8610882487532389,-8072702332061615),(-2719696793371279,-2039772595028460),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f33844 : AnnotatedLeaf := [⟨⟨600262529135918,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨29174555340649825,[0, 9, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16854945793464079,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25427830374678113,[0, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t33844 : CornerProof.Search := .done
def c33853 : Cut := ⟨33853,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(4759469388399736,5439393586742556),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f33853 : AnnotatedLeaf := [⟨⟨29440556712499815,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16508922688023211,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2318654200915291,[0, 9, 6, 2, 1, 11, 3, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23789460436489617,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t33853 : CornerProof.Search := .done
def c33854 : Cut := ⟨33854,[(70742377520284405,75458536021636699),(353711887601422013,357249006477436233),(0,14148475504056880),(0,2719696793371278),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f33854 : AnnotatedLeaf := [⟨⟨1299150141915835,[0, 6, 2, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3718395951474539,[0, 9, 2, 7, 1, 8, 4]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2296516090414206,[0, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨64743531854123354,[0, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t33854 : CornerProof.Search := .done
def c33856 : Cut := ⟨33856,[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1140812946504713)]⟩
def f33856 : AnnotatedLeaf := [⟨⟨600262529135918,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29174555340649825,[0, 9, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16854945793464079,[0, 9, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩,⟨⟨25427830374678113,[0, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t33856 : CornerProof.Search := .done
def c33859 : Cut := ⟨33859,[(72510936958291515,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-9149062643003164,-8879972565267777),(-2039772595028460,-1359848396685640),(-11032693187150874,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f33859 : AnnotatedLeaf := [⟨⟨11909779879105194,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨43765436351317959,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1372806333677494,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15009571473827287,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t33859 : CornerProof.Search := .done
def c33865 : Cut := ⟨33865,[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f33865 : AnnotatedLeaf := [⟨⟨21811350641170355,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14261077539213953,[0, 6, 2, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨11549362421419068,[0, 9, 6, 2, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨24435803436124558,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33865 : CornerProof.Search := .done
def cuts : List Cut := [c33810,c33815,c33821,c33825,c33829,c33830,c33831,c33832,c33836,c33839,c33841,c33843,c33844,c33853,c33854,c33856,c33859,c33865]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33810,t33810,c33810.box),(f33815,t33815,c33815.box),(f33821,t33821,c33821.box),(f33825,t33825,c33825.box),(f33829,t33829,c33829.box),(f33830,t33830,c33830.box),(f33831,t33831,c33831.box),(f33832,t33832,c33832.box),(f33836,t33836,c33836.box),(f33839,t33839,c33839.box),(f33841,t33841,c33841.box),(f33843,t33843,c33843.box),(f33844,t33844,c33844.box),(f33853,t33853,c33853.box),(f33854,t33854,c33854.box),(f33856,t33856,c33856.box),(f33859,t33859,c33859.box),(f33865,t33865,c33865.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33810 : FifthStrict.CornerKernel.rawCheck f33810 t33810 c33810.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33810 : StrictCut c33810 := physical c33810 f33810 t33810 check33810
theorem check33815 : FifthStrict.CornerKernel.rawCheck f33815 t33815 c33815.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33815 : StrictCut c33815 := physical c33815 f33815 t33815 check33815
theorem check33821 : FifthStrict.CornerKernel.rawCheck f33821 t33821 c33821.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33821 : StrictCut c33821 := physical c33821 f33821 t33821 check33821
theorem check33825 : FifthStrict.CornerKernel.rawCheck f33825 t33825 c33825.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33825 : StrictCut c33825 := physical c33825 f33825 t33825 check33825
theorem check33829 : FifthStrict.CornerKernel.rawCheck f33829 t33829 c33829.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33829 : StrictCut c33829 := physical c33829 f33829 t33829 check33829
theorem check33830 : FifthStrict.CornerKernel.rawCheck f33830 t33830 c33830.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33830 : StrictCut c33830 := physical c33830 f33830 t33830 check33830
theorem check33831 : FifthStrict.CornerKernel.rawCheck f33831 t33831 c33831.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33831 : StrictCut c33831 := physical c33831 f33831 t33831 check33831
theorem check33832 : FifthStrict.CornerKernel.rawCheck f33832 t33832 c33832.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33832 : StrictCut c33832 := physical c33832 f33832 t33832 check33832
theorem check33836 : FifthStrict.CornerKernel.rawCheck f33836 t33836 c33836.box = true := check_of_batch batchCheckOK 8 rfl
theorem area33836 : StrictCut c33836 := physical c33836 f33836 t33836 check33836
theorem check33839 : FifthStrict.CornerKernel.rawCheck f33839 t33839 c33839.box = true := check_of_batch batchCheckOK 9 rfl
theorem area33839 : StrictCut c33839 := physical c33839 f33839 t33839 check33839
theorem check33841 : FifthStrict.CornerKernel.rawCheck f33841 t33841 c33841.box = true := check_of_batch batchCheckOK 10 rfl
theorem area33841 : StrictCut c33841 := physical c33841 f33841 t33841 check33841
theorem check33843 : FifthStrict.CornerKernel.rawCheck f33843 t33843 c33843.box = true := check_of_batch batchCheckOK 11 rfl
theorem area33843 : StrictCut c33843 := physical c33843 f33843 t33843 check33843
theorem check33844 : FifthStrict.CornerKernel.rawCheck f33844 t33844 c33844.box = true := check_of_batch batchCheckOK 12 rfl
theorem area33844 : StrictCut c33844 := physical c33844 f33844 t33844 check33844
theorem check33853 : FifthStrict.CornerKernel.rawCheck f33853 t33853 c33853.box = true := check_of_batch batchCheckOK 13 rfl
theorem area33853 : StrictCut c33853 := physical c33853 f33853 t33853 check33853
theorem check33854 : FifthStrict.CornerKernel.rawCheck f33854 t33854 c33854.box = true := check_of_batch batchCheckOK 14 rfl
theorem area33854 : StrictCut c33854 := physical c33854 f33854 t33854 check33854
theorem check33856 : FifthStrict.CornerKernel.rawCheck f33856 t33856 c33856.box = true := check_of_batch batchCheckOK 15 rfl
theorem area33856 : StrictCut c33856 := physical c33856 f33856 t33856 check33856
theorem check33859 : FifthStrict.CornerKernel.rawCheck f33859 t33859 c33859.box = true := check_of_batch batchCheckOK 16 rfl
theorem area33859 : StrictCut c33859 := physical c33859 f33859 t33859 check33859
theorem check33865 : FifthStrict.CornerKernel.rawCheck f33865 t33865 c33865.box = true := check_of_batch batchCheckOK 17 rfl
theorem area33865 : StrictCut c33865 := physical c33865 f33865 t33865 check33865
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33810
  · exact area33815
  · exact area33821
  · exact area33825
  · exact area33829
  · exact area33830
  · exact area33831
  · exact area33832
  · exact area33836
  · exact area33839
  · exact area33841
  · exact area33843
  · exact area33844
  · exact area33853
  · exact area33854
  · exact area33856
  · exact area33859
  · exact area33865
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0586
