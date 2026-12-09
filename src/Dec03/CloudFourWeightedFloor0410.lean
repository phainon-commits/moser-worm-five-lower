import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0410
def c3558 : Cut := ⟨3558,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f3558 : AnnotatedLeaf := [⟨⟨36863803842246200,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨6629434774913942,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13587436326298714,[2, 7, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14976919094469078,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t3558 : CornerProof.Search := .done
def c3559 : Cut := ⟨3559,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f3559 : AnnotatedLeaf := [⟨⟨8292313782912795,[0, 6, 2, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨913763864118202,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨6995361468375758,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨55856154922521178,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩]
def t3559 : CornerProof.Search := .done
def c3560 : Cut := ⟨3560,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-12238635570170754,-10878787173485114),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f3560 : AnnotatedLeaf := [⟨⟨17972557835158296,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨5007102714228863,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15498125276053764,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33579808212487010,[6, 2, 7, 10, 1, 8, 4, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t3560 : CornerProof.Search := .done
def c3562 : Cut := ⟨3562,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f3562 : AnnotatedLeaf := [⟨⟨8292313782912795,[0, 6, 2, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨913763864118202,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨6995361468375758,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨55856154922521178,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩]
def t3562 : CornerProof.Search := .done
def c3563 : Cut := ⟨3563,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f3563 : AnnotatedLeaf := [⟨⟨8292313782912795,[0, 6, 2, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨913763864118202,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨6995361468375758,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨55856154922521178,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩]
def t3563 : CornerProof.Search := .done
def c3566 : Cut := ⟨3566,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-7534522176590841,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f3566 : AnnotatedLeaf := [⟨⟨8292313782912795,[0, 6, 2, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨913763864118202,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨6995361468375758,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨55856154922521178,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩]
def t3566 : CornerProof.Search := .done
def c3586 : Cut := ⟨3586,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f3586 : AnnotatedLeaf := [⟨⟨45074495349162732,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13030360638471126,[0, 6, 2, 7, 10, 11, 1, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨5678483421948974,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨8274254628345102,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t3586 : CornerProof.Search := .done
def c3590 : Cut := ⟨3590,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f3590 : AnnotatedLeaf := [⟨⟨33567604355755569,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨923259685927610,[0, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11726099679309062,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25840630316935693,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t3590 : CornerProof.Search := .done
def c3593 : Cut := ⟨3593,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f3593 : AnnotatedLeaf := [⟨⟨13110685328215431,[0, 9, 6, 2, 7, 1, 3, 8, 4, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4781818825809736,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19942982255727849,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨34222107628174918,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 3 9 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩]
def t3593 : CornerProof.Search := .done
def c3596 : Cut := ⟨3596,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(0,2719696793371278),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f3596 : AnnotatedLeaf := [⟨⟨9429950854725567,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨28439788276468566,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24907077322897581,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9280777583836219,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t3596 : CornerProof.Search := .done
def c3598 : Cut := ⟨3598,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f3598 : AnnotatedLeaf := [⟨⟨12355520013315690,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨26886724611100830,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6575600539778771,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26239748873732643,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t3598 : CornerProof.Search := .done
def c3599 : Cut := ⟨3599,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f3599 : AnnotatedLeaf := [⟨⟨9429950854725567,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨28439788276468566,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24907077322897581,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9280777583836219,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t3599 : CornerProof.Search := .done
def c3629 : Cut := ⟨3629,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f3629 : AnnotatedLeaf := [⟨⟨2333510675366060,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.rotate 4 .terminal)⟩,⟨⟨26006123382054903,[9, 6, 2, 7, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨20126466686767079,[6, 2, 7, 1, 8, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23591493293739892,[4, 0, 9, 6, 2, 1, 8]⟩,(.rotate 4 .terminal)⟩]
def t3629 : CornerProof.Search := .done
def c3639 : Cut := ⟨3639,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f3639 : AnnotatedLeaf := [⟨⟨13793043866272033,[9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1062968046801629,[0, 9, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨32966553627688722,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨24235028497165550,[0, 9, 6, 2, 7, 1, 5]⟩,.terminal⟩]
def t3639 : CornerProof.Search := .done
def c3644 : Cut := ⟨3644,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f3644 : AnnotatedLeaf := [⟨⟨17384165731760645,[0, 9, 8, 2, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14529434013113874,[0, 9, 8, 2, 1, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨1139409842173016,[0, 9, 8, 2, 10, 1, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨39004584450880399,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def t3644 : CornerProof.Search := .done
def c3648 : Cut := ⟨3648,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f3648 : AnnotatedLeaf := [⟨⟨8629766549144314,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32752718393925528,[0, 8, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11699473377779632,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨18975635717078460,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t3648 : CornerProof.Search := .done
def c3652 : Cut := ⟨3652,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f3652 : AnnotatedLeaf := [⟨⟨34144947419730382,[0, 9, 8, 5, 1, 7, 12]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3377829063909170,[0, 2, 10, 1, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5562992392528745,[0, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28971825161759637,[0, 9, 8, 5, 10, 1, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t3652 : CornerProof.Search := .done
def c3655 : Cut := ⟨3655,[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-9464744080179563),(0,2719696793371278),(-2152720621883098,0)]⟩
def f3655 : AnnotatedLeaf := [⟨⟨11004524925888199,[0, 2, 1, 7, 12]⟩,.terminal⟩,⟨⟨3001682439249198,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14225160129010212,[0, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨43826226543780326,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t3655 : CornerProof.Search := .done
def cuts : List Cut := [c3558,c3559,c3560,c3562,c3563,c3566,c3586,c3590,c3593,c3596,c3598,c3599,c3629,c3639,c3644,c3648,c3652,c3655]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3558,t3558,c3558.box),(f3559,t3559,c3559.box),(f3560,t3560,c3560.box),(f3562,t3562,c3562.box),(f3563,t3563,c3563.box),(f3566,t3566,c3566.box),(f3586,t3586,c3586.box),(f3590,t3590,c3590.box),(f3593,t3593,c3593.box),(f3596,t3596,c3596.box),(f3598,t3598,c3598.box),(f3599,t3599,c3599.box),(f3629,t3629,c3629.box),(f3639,t3639,c3639.box),(f3644,t3644,c3644.box),(f3648,t3648,c3648.box),(f3652,t3652,c3652.box),(f3655,t3655,c3655.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3558 : FifthStrict.CornerKernel.rawCheck f3558 t3558 c3558.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3558 : StrictCut c3558 := physical c3558 f3558 t3558 check3558
theorem check3559 : FifthStrict.CornerKernel.rawCheck f3559 t3559 c3559.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3559 : StrictCut c3559 := physical c3559 f3559 t3559 check3559
theorem check3560 : FifthStrict.CornerKernel.rawCheck f3560 t3560 c3560.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3560 : StrictCut c3560 := physical c3560 f3560 t3560 check3560
theorem check3562 : FifthStrict.CornerKernel.rawCheck f3562 t3562 c3562.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3562 : StrictCut c3562 := physical c3562 f3562 t3562 check3562
theorem check3563 : FifthStrict.CornerKernel.rawCheck f3563 t3563 c3563.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3563 : StrictCut c3563 := physical c3563 f3563 t3563 check3563
theorem check3566 : FifthStrict.CornerKernel.rawCheck f3566 t3566 c3566.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3566 : StrictCut c3566 := physical c3566 f3566 t3566 check3566
theorem check3586 : FifthStrict.CornerKernel.rawCheck f3586 t3586 c3586.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3586 : StrictCut c3586 := physical c3586 f3586 t3586 check3586
theorem check3590 : FifthStrict.CornerKernel.rawCheck f3590 t3590 c3590.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3590 : StrictCut c3590 := physical c3590 f3590 t3590 check3590
theorem check3593 : FifthStrict.CornerKernel.rawCheck f3593 t3593 c3593.box = true := check_of_batch batchCheckOK 8 rfl
theorem area3593 : StrictCut c3593 := physical c3593 f3593 t3593 check3593
theorem check3596 : FifthStrict.CornerKernel.rawCheck f3596 t3596 c3596.box = true := check_of_batch batchCheckOK 9 rfl
theorem area3596 : StrictCut c3596 := physical c3596 f3596 t3596 check3596
theorem check3598 : FifthStrict.CornerKernel.rawCheck f3598 t3598 c3598.box = true := check_of_batch batchCheckOK 10 rfl
theorem area3598 : StrictCut c3598 := physical c3598 f3598 t3598 check3598
theorem check3599 : FifthStrict.CornerKernel.rawCheck f3599 t3599 c3599.box = true := check_of_batch batchCheckOK 11 rfl
theorem area3599 : StrictCut c3599 := physical c3599 f3599 t3599 check3599
theorem check3629 : FifthStrict.CornerKernel.rawCheck f3629 t3629 c3629.box = true := check_of_batch batchCheckOK 12 rfl
theorem area3629 : StrictCut c3629 := physical c3629 f3629 t3629 check3629
theorem check3639 : FifthStrict.CornerKernel.rawCheck f3639 t3639 c3639.box = true := check_of_batch batchCheckOK 13 rfl
theorem area3639 : StrictCut c3639 := physical c3639 f3639 t3639 check3639
theorem check3644 : FifthStrict.CornerKernel.rawCheck f3644 t3644 c3644.box = true := check_of_batch batchCheckOK 14 rfl
theorem area3644 : StrictCut c3644 := physical c3644 f3644 t3644 check3644
theorem check3648 : FifthStrict.CornerKernel.rawCheck f3648 t3648 c3648.box = true := check_of_batch batchCheckOK 15 rfl
theorem area3648 : StrictCut c3648 := physical c3648 f3648 t3648 check3648
theorem check3652 : FifthStrict.CornerKernel.rawCheck f3652 t3652 c3652.box = true := check_of_batch batchCheckOK 16 rfl
theorem area3652 : StrictCut c3652 := physical c3652 f3652 t3652 check3652
theorem check3655 : FifthStrict.CornerKernel.rawCheck f3655 t3655 c3655.box = true := check_of_batch batchCheckOK 17 rfl
theorem area3655 : StrictCut c3655 := physical c3655 f3655 t3655 check3655
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3558
  · exact area3559
  · exact area3560
  · exact area3562
  · exact area3563
  · exact area3566
  · exact area3586
  · exact area3590
  · exact area3593
  · exact area3596
  · exact area3598
  · exact area3599
  · exact area3629
  · exact area3639
  · exact area3644
  · exact area3648
  · exact area3652
  · exact area3655
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0410
