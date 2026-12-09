import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0621
def c8713 : Cut := ⟨8713,[(70742377520284405,75458536021636699),(155633230544625685,159170349420639905),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f8713 : AnnotatedLeaf := [⟨⟨31948735211986595,[4, 7, 8, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2546692779096894,[4, 7, 8, 10, 1, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨210332009713851,[4, 7, 8, 5, 10, 1, 11]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23816121962456433,[4, 9, 8, 2, 5, 10, 1, 11]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨13535712074674161,[4, 9, 8, 10, 1, 6]⟩,(.rotate 3 .terminal)⟩]
def t8713 : CornerProof.Search := .done
def c8733 : Cut := ⟨8733,[(70742377520284405,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f8733 : AnnotatedLeaf := [⟨⟨8579769891924256,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨6688063853212715,[0, 9, 8, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12054349390311459,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26401261575255422,[0, 9, 7, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18334149327224082,[0, 9, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t8733 : CornerProof.Search := .done
def c8734 : Cut := ⟨8734,[(70742377520284405,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f8734 : AnnotatedLeaf := [⟨⟨8579769891924256,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨6688063853212715,[0, 9, 8, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12054349390311459,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26401261575255422,[0, 9, 7, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18334149327224082,[0, 9, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t8734 : CornerProof.Search := .done
def c8774 : Cut := ⟨8774,[(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f8774 : AnnotatedLeaf := [⟨⟨295913012712847,[0, 9, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨12050711995022018,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨8869020675665138,[0, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨25024788446790119,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨25817159907737811,[0, 9, 6, 2, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩]
def t8774 : CornerProof.Search := .done
def c8776 : Cut := ⟨8776,[(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f8776 : AnnotatedLeaf := [⟨⟨295913012712847,[0, 9, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨12050711995022018,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨8869020675665138,[0, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨25024788446790119,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨25817159907737811,[0, 9, 6, 2, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩]
def t8776 : CornerProof.Search := .done
def c8777 : Cut := ⟨8777,[(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f8777 : AnnotatedLeaf := [⟨⟨295913012712847,[0, 9, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨12050711995022018,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨8869020675665138,[0, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨25024788446790119,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨25817159907737811,[0, 9, 6, 2, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩]
def t8777 : CornerProof.Search := .done
def c8785 : Cut := ⟨8785,[(61310060517579817,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f8785 : AnnotatedLeaf := [⟨⟨22862085686404948,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18457279902764213,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9161585316098232,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17164620708919314,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4412022423741227,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t8785 : CornerProof.Search := .done
def c8790 : Cut := ⟨8790,[(61310060517579817,63668139768255964),(318340698841279812,321877817717294032),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f8790 : AnnotatedLeaf := [⟨⟨22862085686404948,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18457279902764213,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9161585316098232,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17164620708919314,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4412022423741227,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t8790 : CornerProof.Search := .done
def c8803 : Cut := ⟨8803,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-8542602152573929,-6458161865649292),(-18357953355256130,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f8803 : AnnotatedLeaf := [⟨⟨5423838730090371,[0, 6, 2, 10, 1, 12, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21756823578897945,[0, 6, 2, 1, 11, 3, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24391608496088463,[6, 2, 10, 1, 3, 4, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13397581558013531,[6, 2, 1, 8, 4, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨7087741674837624,[0, 6, 2, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t8803 : CornerProof.Search := .done
def c8804 : Cut := ⟨8804,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-6458161865649292),(-18357953355256130,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f8804 : AnnotatedLeaf := [⟨⟨5968782709771920,[4, 0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16532569668010881,[4, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17088781947603058,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20261860868089852,[4, 0, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12205598844452223,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t8804 : CornerProof.Search := .done
def c8810 : Cut := ⟨8810,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-6458161865649292),(-18357953355256130,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f8810 : AnnotatedLeaf := [⟨⟨5968782709771920,[4, 0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16532569668010881,[4, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17088781947603058,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20261860868089852,[4, 0, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12205598844452223,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t8810 : CornerProof.Search := .done
def c8827 : Cut := ⟨8827,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8808398117397871),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f8827 : AnnotatedLeaf := [⟨⟨215333527316024,[2, 1, 11, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15557405185171323,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨163913516440934,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨26817355053550893,[0, 9, 6, 2, 7, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨29303586755448760,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t8827 : CornerProof.Search := .done
def c8859 : Cut := ⟨8859,[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8072702332061615,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f8859 : AnnotatedLeaf := [⟨⟨6144190715467380,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨13802074123956866,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21878252154066899,[6, 2, 7, 10, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10429308186892771,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19803768857544017,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8859 : CornerProof.Search := .done
def c8865 : Cut := ⟨8865,[(71626657239287959,71921417145622478),(344869090411386463,345753370130390018),(5305678314021330,7074237752028440),(-16998104958570491,-16318180760227671),(-8072702332061615,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f8865 : AnnotatedLeaf := [⟨⟨6144190715467380,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨13802074123956866,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21878252154066899,[6, 2, 7, 10, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10429308186892771,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19803768857544017,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8865 : CornerProof.Search := .done
def c8878 : Cut := ⟨8878,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11898673470999344),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9132027507196656),(-2719696793371279,-1359848396685640),(-2152720621883098,-332854923563460)]⟩
def f8878 : AnnotatedLeaf := [⟨⟨5655313879046831,[6, 2, 1, 11, 12, 0]⟩,.terminal⟩,⟨⟨2006409046283371,[0, 9, 6, 2, 1, 11, 8, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23660525693807326,[2, 7, 10, 1, 11, 5, 4, 0, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨37663707590750060,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨3071637828040346,[2, 7, 1, 11, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t8878 : CornerProof.Search := .done
def c8959 : Cut := ⟨8959,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f8959 : AnnotatedLeaf := [⟨⟨9309492607117927,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1963102576381764,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11887240191632536,[0, 9, 6, 2, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25076768777516447,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23820989885279259,[0, 6, 2, 7, 10, 1, 5, 12]⟩,.terminal⟩]
def t8959 : CornerProof.Search := .done
def c8961 : Cut := ⟨8961,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f8961 : AnnotatedLeaf := [⟨⟨9309492607117927,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1963102576381764,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11887240191632536,[0, 9, 6, 2, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25076768777516447,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23820989885279259,[0, 6, 2, 7, 10, 1, 5, 12]⟩,.terminal⟩]
def t8961 : CornerProof.Search := .done
def c9017 : Cut := ⟨9017,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8610882487532389,-7534522176590841),(-12918559768513574,-12238635570170754),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-538727072609522)]⟩
def f9017 : AnnotatedLeaf := [⟨⟨28978293411688452,[12, 0, 6, 2, 1, 3]⟩,(.rotate 1 .terminal)⟩,⟨⟨12753290038080850,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4312116659277867,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11515109267632387,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14498784661248378,[0, 6, 2, 10, 1, 8, 4, 12]⟩,.terminal⟩]
def t9017 : CornerProof.Search := .done
def cuts : List Cut := [c8713,c8733,c8734,c8774,c8776,c8777,c8785,c8790,c8803,c8804,c8810,c8827,c8859,c8865,c8878,c8959,c8961,c9017]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f8713,t8713,c8713.box),(f8733,t8733,c8733.box),(f8734,t8734,c8734.box),(f8774,t8774,c8774.box),(f8776,t8776,c8776.box),(f8777,t8777,c8777.box),(f8785,t8785,c8785.box),(f8790,t8790,c8790.box),(f8803,t8803,c8803.box),(f8804,t8804,c8804.box),(f8810,t8810,c8810.box),(f8827,t8827,c8827.box),(f8859,t8859,c8859.box),(f8865,t8865,c8865.box),(f8878,t8878,c8878.box),(f8959,t8959,c8959.box),(f8961,t8961,c8961.box),(f9017,t9017,c9017.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check8713 : FifthStrict.CornerKernel.rawCheck f8713 t8713 c8713.box = true := check_of_batch batchCheckOK 0 rfl
theorem area8713 : StrictCut c8713 := physical c8713 f8713 t8713 check8713
theorem check8733 : FifthStrict.CornerKernel.rawCheck f8733 t8733 c8733.box = true := check_of_batch batchCheckOK 1 rfl
theorem area8733 : StrictCut c8733 := physical c8733 f8733 t8733 check8733
theorem check8734 : FifthStrict.CornerKernel.rawCheck f8734 t8734 c8734.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8734 : StrictCut c8734 := physical c8734 f8734 t8734 check8734
theorem check8774 : FifthStrict.CornerKernel.rawCheck f8774 t8774 c8774.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8774 : StrictCut c8774 := physical c8774 f8774 t8774 check8774
theorem check8776 : FifthStrict.CornerKernel.rawCheck f8776 t8776 c8776.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8776 : StrictCut c8776 := physical c8776 f8776 t8776 check8776
theorem check8777 : FifthStrict.CornerKernel.rawCheck f8777 t8777 c8777.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8777 : StrictCut c8777 := physical c8777 f8777 t8777 check8777
theorem check8785 : FifthStrict.CornerKernel.rawCheck f8785 t8785 c8785.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8785 : StrictCut c8785 := physical c8785 f8785 t8785 check8785
theorem check8790 : FifthStrict.CornerKernel.rawCheck f8790 t8790 c8790.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8790 : StrictCut c8790 := physical c8790 f8790 t8790 check8790
theorem check8803 : FifthStrict.CornerKernel.rawCheck f8803 t8803 c8803.box = true := check_of_batch batchCheckOK 8 rfl
theorem area8803 : StrictCut c8803 := physical c8803 f8803 t8803 check8803
theorem check8804 : FifthStrict.CornerKernel.rawCheck f8804 t8804 c8804.box = true := check_of_batch batchCheckOK 9 rfl
theorem area8804 : StrictCut c8804 := physical c8804 f8804 t8804 check8804
theorem check8810 : FifthStrict.CornerKernel.rawCheck f8810 t8810 c8810.box = true := check_of_batch batchCheckOK 10 rfl
theorem area8810 : StrictCut c8810 := physical c8810 f8810 t8810 check8810
theorem check8827 : FifthStrict.CornerKernel.rawCheck f8827 t8827 c8827.box = true := check_of_batch batchCheckOK 11 rfl
theorem area8827 : StrictCut c8827 := physical c8827 f8827 t8827 check8827
theorem check8859 : FifthStrict.CornerKernel.rawCheck f8859 t8859 c8859.box = true := check_of_batch batchCheckOK 12 rfl
theorem area8859 : StrictCut c8859 := physical c8859 f8859 t8859 check8859
theorem check8865 : FifthStrict.CornerKernel.rawCheck f8865 t8865 c8865.box = true := check_of_batch batchCheckOK 13 rfl
theorem area8865 : StrictCut c8865 := physical c8865 f8865 t8865 check8865
theorem check8878 : FifthStrict.CornerKernel.rawCheck f8878 t8878 c8878.box = true := check_of_batch batchCheckOK 14 rfl
theorem area8878 : StrictCut c8878 := physical c8878 f8878 t8878 check8878
theorem check8959 : FifthStrict.CornerKernel.rawCheck f8959 t8959 c8959.box = true := check_of_batch batchCheckOK 15 rfl
theorem area8959 : StrictCut c8959 := physical c8959 f8959 t8959 check8959
theorem check8961 : FifthStrict.CornerKernel.rawCheck f8961 t8961 c8961.box = true := check_of_batch batchCheckOK 16 rfl
theorem area8961 : StrictCut c8961 := physical c8961 f8961 t8961 check8961
theorem check9017 : FifthStrict.CornerKernel.rawCheck f9017 t9017 c9017.box = true := check_of_batch batchCheckOK 17 rfl
theorem area9017 : StrictCut c9017 := physical c9017 f9017 t9017 check9017
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area8713
  · exact area8733
  · exact area8734
  · exact area8774
  · exact area8776
  · exact area8777
  · exact area8785
  · exact area8790
  · exact area8803
  · exact area8804
  · exact area8810
  · exact area8827
  · exact area8859
  · exact area8865
  · exact area8878
  · exact area8959
  · exact area8961
  · exact area9017
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0621
