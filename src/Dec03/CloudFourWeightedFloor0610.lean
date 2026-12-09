import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0610
def c6194 : Cut := ⟨6194,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6194 : AnnotatedLeaf := [⟨⟨8247067081941809,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨972018536874025,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25329877273527757,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16710603751227246,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20798027394357097,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t6194 : CornerProof.Search := .done
def c6269 : Cut := ⟨6269,[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-9967525942579205),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6269 : AnnotatedLeaf := [⟨⟨32003637117863191,[2, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17518299916871765,[9, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨5702119105426949,[2, 5, 10, 1, 6, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7596776551132689,[2, 10, 1, 4, 0, 8]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9236761346633339,[2, 5, 1, 4, 9, 8]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩]
def t6269 : CornerProof.Search := .done
def c6270 : Cut := ⟨6270,[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-15785092194351616,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6270 : AnnotatedLeaf := [⟨⟨10556658022794198,[2, 1, 6, 12, 9]⟩,.terminal⟩,⟨⟨5134681116818579,[2, 10, 1, 6, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15515743790141602,[0, 8, 5, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22292332415242545,[8, 5, 10, 1, 4, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18558178692931009,[2, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t6270 : CornerProof.Search := .done
def c6273 : Cut := ⟨6273,[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12295261490013503,-10763603109415486),(-19862897013368532,-16318180760227671),(-12916323731298583,-11340980434315071),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6273 : AnnotatedLeaf := [⟨⟨32003637117863191,[2, 1, 11, 6, 4, 0]⟩,.terminal⟩,⟨⟨17518299916871765,[9, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨5702119105426949,[2, 5, 10, 1, 6, 4, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨7596776551132689,[2, 10, 1, 4, 0, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨9236761346633339,[2, 5, 1, 4, 9, 8]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t6273 : CornerProof.Search := .done
def c6275 : Cut := ⟨6275,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-10544677006633512),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6275 : AnnotatedLeaf := [⟨⟨32003637117863191,[2, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17518299916871765,[9, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨5702119105426949,[2, 5, 10, 1, 6, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7596776551132689,[2, 10, 1, 4, 0, 8]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9236761346633339,[2, 5, 1, 4, 9, 8]⟩,(.cut 2 4 true (.side 4 true) .terminal .terminal)⟩]
def t6275 : CornerProof.Search := .done
def c6277 : Cut := ⟨6277,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-9433432893842262),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6277 : AnnotatedLeaf := [⟨⟨32003637117863191,[2, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17518299916871765,[9, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨5702119105426949,[2, 5, 10, 1, 6, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7596776551132689,[2, 10, 1, 4, 0, 8]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9236761346633339,[2, 5, 1, 4, 9, 8]⟩,(.cut 2 4 true (.side 4 true) .terminal .terminal)⟩]
def t6277 : CornerProof.Search := .done
def c6278 : Cut := ⟨6278,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16635413597403708,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6278 : AnnotatedLeaf := [⟨⟨10556658022794198,[2, 1, 6, 12, 9]⟩,.terminal⟩,⟨⟨5134681116818579,[2, 10, 1, 6, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15515743790141602,[0, 8, 5, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22292332415242545,[8, 5, 10, 1, 4, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18558178692931009,[2, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t6278 : CornerProof.Search := .done
def c6279 : Cut := ⟨6279,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-19037877553598949,-16459908680213049),(-11962830985678927,-10763603109415486),(-18923556379217925,-16318180760227671),(-12916323731298583,-11767320718655518),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6279 : AnnotatedLeaf := [⟨⟨32003637117863191,[2, 1, 11, 6, 4, 0]⟩,.terminal⟩,⟨⟨17518299916871765,[9, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨5702119105426949,[2, 5, 10, 1, 6, 4, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨7596776551132689,[2, 10, 1, 4, 0, 8]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9236761346633339,[2, 5, 1, 4, 9, 8]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t6279 : CornerProof.Search := .done
def c6282 : Cut := ⟨6282,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10547569398458194),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6282 : AnnotatedLeaf := [⟨⟨32003637117863191,[2, 1, 11, 6, 4, 0]⟩,.terminal⟩,⟨⟨17518299916871765,[9, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨5702119105426949,[2, 5, 10, 1, 6, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7596776551132689,[2, 10, 1, 4, 0, 8]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9236761346633339,[2, 5, 1, 4, 9, 8]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t6282 : CornerProof.Search := .done
def c6286 : Cut := ⟨6286,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16489220988891738,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6286 : AnnotatedLeaf := [⟨⟨7508855910112876,[2, 5, 10, 1, 6, 12, 9]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨17595675001061722,[9, 8, 1, 6, 12]⟩,.terminal⟩,⟨⟨21192904450836823,[2, 5, 10, 1, 11, 6, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8783837070297262,[8, 10, 1, 6, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16976321605619252,[8, 5, 10, 1, 11, 6, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t6286 : CornerProof.Search := .done
def c6300 : Cut := ⟨6300,[(63668139768255964,64257659580925000),(335142013502347357,336026293221350912),(0,3537118876014220),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6300 : AnnotatedLeaf := [⟨⟨5946469859627607,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21400182566257570,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨190527772435533,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36817587685073544,[0, 9, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 4 9 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7702826154533679,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t6300 : CornerProof.Search := .done
def c6301 : Cut := ⟨6301,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f6301 : AnnotatedLeaf := [⟨⟨7616155432242873,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6162759236875014,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11426814431526734,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18040321733340286,[2, 7, 10, 1, 4, 5, 12, 0, 6]⟩,(.cut 1 6 true (.side 10 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨28811543203943026,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t6301 : CornerProof.Search := .done
def c6309 : Cut := ⟨6309,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f6309 : AnnotatedLeaf := [⟨⟨10939772891086558,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20041047793313620,[2, 7, 1, 4, 5, 12, 0, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4582002248269431,[2, 7, 1, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16978336967488561,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨19516434137769763,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6309 : CornerProof.Search := .done
def c6315 : Cut := ⟨6315,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-7387393539932318,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6315 : AnnotatedLeaf := [⟨⟨5946469859627607,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21400182566257570,[0, 6, 2, 10, 1, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨190527772435533,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36817587685073544,[0, 9, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7702826154533679,[0, 9, 2, 10, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t6315 : CornerProof.Search := .done
def c6319 : Cut := ⟨6319,[(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-7509793451468904,-6458161865649292),(5439393586742556,8159090380113834),(-7534522176590841,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6319 : AnnotatedLeaf := [⟨⟨5946469859627607,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21400182566257570,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨190527772435533,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨36817587685073544,[0, 9, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7702826154533679,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t6319 : CornerProof.Search := .done
def c6331 : Cut := ⟨6331,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f6331 : AnnotatedLeaf := [⟨⟨33499249518235614,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1645447408001623,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨10898096364003766,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17078521882971039,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨8936278864715891,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t6331 : CornerProof.Search := .done
def c6332 : Cut := ⟨6332,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f6332 : AnnotatedLeaf := [⟨⟨33499249518235614,[0, 6, 2, 7, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨1645447408001623,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨10898096364003766,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17078521882971039,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨8936278864715891,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t6332 : CornerProof.Search := .done
def c6382 : Cut := ⟨6382,[(69563337894946331,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-8072702332061615,-7534522176590841),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f6382 : AnnotatedLeaf := [⟨⟨4100774978556356,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1902900690348490,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13545699473380600,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨19746174735838976,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨32762044159803511,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t6382 : CornerProof.Search := .done
def cuts : List Cut := [c6194,c6269,c6270,c6273,c6275,c6277,c6278,c6279,c6282,c6286,c6300,c6301,c6309,c6315,c6319,c6331,c6332,c6382]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6194,t6194,c6194.box),(f6269,t6269,c6269.box),(f6270,t6270,c6270.box),(f6273,t6273,c6273.box),(f6275,t6275,c6275.box),(f6277,t6277,c6277.box),(f6278,t6278,c6278.box),(f6279,t6279,c6279.box),(f6282,t6282,c6282.box),(f6286,t6286,c6286.box),(f6300,t6300,c6300.box),(f6301,t6301,c6301.box),(f6309,t6309,c6309.box),(f6315,t6315,c6315.box),(f6319,t6319,c6319.box),(f6331,t6331,c6331.box),(f6332,t6332,c6332.box),(f6382,t6382,c6382.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6194 : FifthStrict.CornerKernel.rawCheck f6194 t6194 c6194.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6194 : StrictCut c6194 := physical c6194 f6194 t6194 check6194
theorem check6269 : FifthStrict.CornerKernel.rawCheck f6269 t6269 c6269.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6269 : StrictCut c6269 := physical c6269 f6269 t6269 check6269
theorem check6270 : FifthStrict.CornerKernel.rawCheck f6270 t6270 c6270.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6270 : StrictCut c6270 := physical c6270 f6270 t6270 check6270
theorem check6273 : FifthStrict.CornerKernel.rawCheck f6273 t6273 c6273.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6273 : StrictCut c6273 := physical c6273 f6273 t6273 check6273
theorem check6275 : FifthStrict.CornerKernel.rawCheck f6275 t6275 c6275.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6275 : StrictCut c6275 := physical c6275 f6275 t6275 check6275
theorem check6277 : FifthStrict.CornerKernel.rawCheck f6277 t6277 c6277.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6277 : StrictCut c6277 := physical c6277 f6277 t6277 check6277
theorem check6278 : FifthStrict.CornerKernel.rawCheck f6278 t6278 c6278.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6278 : StrictCut c6278 := physical c6278 f6278 t6278 check6278
theorem check6279 : FifthStrict.CornerKernel.rawCheck f6279 t6279 c6279.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6279 : StrictCut c6279 := physical c6279 f6279 t6279 check6279
theorem check6282 : FifthStrict.CornerKernel.rawCheck f6282 t6282 c6282.box = true := check_of_batch batchCheckOK 8 rfl
theorem area6282 : StrictCut c6282 := physical c6282 f6282 t6282 check6282
theorem check6286 : FifthStrict.CornerKernel.rawCheck f6286 t6286 c6286.box = true := check_of_batch batchCheckOK 9 rfl
theorem area6286 : StrictCut c6286 := physical c6286 f6286 t6286 check6286
theorem check6300 : FifthStrict.CornerKernel.rawCheck f6300 t6300 c6300.box = true := check_of_batch batchCheckOK 10 rfl
theorem area6300 : StrictCut c6300 := physical c6300 f6300 t6300 check6300
theorem check6301 : FifthStrict.CornerKernel.rawCheck f6301 t6301 c6301.box = true := check_of_batch batchCheckOK 11 rfl
theorem area6301 : StrictCut c6301 := physical c6301 f6301 t6301 check6301
theorem check6309 : FifthStrict.CornerKernel.rawCheck f6309 t6309 c6309.box = true := check_of_batch batchCheckOK 12 rfl
theorem area6309 : StrictCut c6309 := physical c6309 f6309 t6309 check6309
theorem check6315 : FifthStrict.CornerKernel.rawCheck f6315 t6315 c6315.box = true := check_of_batch batchCheckOK 13 rfl
theorem area6315 : StrictCut c6315 := physical c6315 f6315 t6315 check6315
theorem check6319 : FifthStrict.CornerKernel.rawCheck f6319 t6319 c6319.box = true := check_of_batch batchCheckOK 14 rfl
theorem area6319 : StrictCut c6319 := physical c6319 f6319 t6319 check6319
theorem check6331 : FifthStrict.CornerKernel.rawCheck f6331 t6331 c6331.box = true := check_of_batch batchCheckOK 15 rfl
theorem area6331 : StrictCut c6331 := physical c6331 f6331 t6331 check6331
theorem check6332 : FifthStrict.CornerKernel.rawCheck f6332 t6332 c6332.box = true := check_of_batch batchCheckOK 16 rfl
theorem area6332 : StrictCut c6332 := physical c6332 f6332 t6332 check6332
theorem check6382 : FifthStrict.CornerKernel.rawCheck f6382 t6382 c6382.box = true := check_of_batch batchCheckOK 17 rfl
theorem area6382 : StrictCut c6382 := physical c6382 f6382 t6382 check6382
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6194
  · exact area6269
  · exact area6270
  · exact area6273
  · exact area6275
  · exact area6277
  · exact area6278
  · exact area6279
  · exact area6282
  · exact area6286
  · exact area6300
  · exact area6301
  · exact area6309
  · exact area6315
  · exact area6319
  · exact area6331
  · exact area6332
  · exact area6382
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0610
