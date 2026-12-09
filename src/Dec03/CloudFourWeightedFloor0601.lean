import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0601
def c4276 : Cut := ⟨4276,[(66026219018932111,75458536021636699),(345753370130390018,346637649849393573),(0,7074237752028440),(-5439393586742557,-2719696793371279),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-4305441243766195,0)]⟩
def f4276 : AnnotatedLeaf := [⟨⟨4127789010273205,[0, 6, 2, 7, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1045655417200482,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 8 true (.side 6 true) (.cut 0 4 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨10060028798061484,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20361396204724123,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨36462724607668638,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t4276 : CornerProof.Search := .done
def c4319 : Cut := ⟨4319,[(16506554754733027,18864634005409174),(141484755040568805,169781706048682566),(0,14148475504056880),(0,10878787173485113),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]⟩
def f4319 : AnnotatedLeaf := [⟨⟨7124081407498943,[0, 8, 3, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨4527583857958416,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨3698163623918733,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18501884220493921,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨38205880928057921,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t4319 : CornerProof.Search := .done
def c4336 : Cut := ⟨4336,[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f4336 : AnnotatedLeaf := [⟨⟨4589762135153378,[8, 9, 1, 11]⟩,.terminal⟩,⟨⟨1079387306351893,[9, 0, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24385206755318946,[4, 9, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37421679967434716,[9, 0, 6, 10, 1, 11, 7, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4581557873669001,[8, 9, 10, 1, 11]⟩,.terminal⟩]
def t4336 : CornerProof.Search := .done
def c4373 : Cut := ⟨4373,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15298294462713442,-14958332363542032),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9114889329030675),(-4079545190056918,-2719696793371279),(-2152720621883098,-529446054497437)]⟩
def f4373 : AnnotatedLeaf := [⟨⟨18144801732017976,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12809534894147066,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25410400867642007,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3765224240049974,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨11927632304070911,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t4373 : CornerProof.Search := .done
def c4382 : Cut := ⟨4382,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15298294462713442,-14958332363542032),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f4382 : AnnotatedLeaf := [⟨⟨4475400396822311,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10043786305833181,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11865237705388668,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23669050058793468,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨22004119571090304,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t4382 : CornerProof.Search := .done
def c4388 : Cut := ⟨4388,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15298294462713442,-14958332363542032),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f4388 : AnnotatedLeaf := [⟨⟨4475400396822311,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10043786305833181,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11865237705388668,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23669050058793468,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨22004119571090304,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t4388 : CornerProof.Search := .done
def c4395 : Cut := ⟨4395,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15298294462713442,-14958332363542032),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f4395 : AnnotatedLeaf := [⟨⟨10375052853807477,[0, 6, 2, 7, 1, 11, 5, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨12910302166395209,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5001075672948343,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3986843059298326,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨39784320285478579,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩]
def t4395 : CornerProof.Search := .done
def c4404 : Cut := ⟨4404,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8610882487532389,-6458161865649292),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4404 : AnnotatedLeaf := [⟨⟨12226021636132833,[9, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15144435691807772,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7046925155097998,[9, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9302961018563953,[0, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28337250536325377,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4404 : CornerProof.Search := .done
def c4405 : Cut := ⟨4405,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8610882487532389,-6458161865649292),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f4405 : AnnotatedLeaf := [⟨⟨12226021636132833,[9, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15144435691807772,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7046925155097998,[9, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9302961018563953,[0, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28337250536325377,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4405 : CornerProof.Search := .done
def c4407 : Cut := ⟨4407,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8610882487532389,-6458161865649292),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4407 : AnnotatedLeaf := [⟨⟨12226021636132833,[9, 6, 2, 7, 1, 3, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨15144435691807772,[0, 6, 2, 7, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨7046925155097998,[9, 6, 2, 7, 1, 8, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨9302961018563953,[0, 6, 2, 7, 1, 8, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨28337250536325377,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4407 : CornerProof.Search := .done
def c4408 : Cut := ⟨4408,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4408 : AnnotatedLeaf := [⟨⟨12226021636132833,[9, 6, 2, 7, 1, 3, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨15144435691807772,[0, 6, 2, 7, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨7046925155097998,[9, 6, 2, 7, 1, 8, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨9302961018563953,[0, 6, 2, 7, 1, 8, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨28337250536325377,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4408 : CornerProof.Search := .done
def c4410 : Cut := ⟨4410,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4410 : AnnotatedLeaf := [⟨⟨12226021636132833,[9, 6, 2, 7, 1, 3, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨15144435691807772,[0, 6, 2, 7, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨7046925155097998,[9, 6, 2, 7, 1, 8, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨9302961018563953,[0, 6, 2, 7, 1, 8, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨28337250536325377,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4410 : CornerProof.Search := .done
def c4414 : Cut := ⟨4414,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4414 : AnnotatedLeaf := [⟨⟨728059554593741,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11931909282569309,[2, 7, 1, 3, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨14012907308250159,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨9341006933153828,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨36043710959360896,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t4414 : CornerProof.Search := .done
def c4417 : Cut := ⟨4417,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4417 : AnnotatedLeaf := [⟨⟨728059554593741,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11931909282569309,[2, 7, 1, 3, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨14012907308250159,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨9341006933153828,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨36043710959360896,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t4417 : CornerProof.Search := .done
def c4421 : Cut := ⟨4421,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f4421 : AnnotatedLeaf := [⟨⟨33298848663746507,[0, 2, 7, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨6622739176646503,[2, 7, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13104636597599106,[0, 2, 7, 10, 1, 3, 12, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12980467888301671,[0, 2, 7, 1, 3, 12, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6050901711634147,[0, 9, 2, 7, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t4421 : CornerProof.Search := .done
def c4422 : Cut := ⟨4422,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-6458161865649292),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4422 : AnnotatedLeaf := [⟨⟨16677031669142379,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9528565769920766,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4598025263094058,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5124982015420904,[0, 9, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨36128989320349827,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4422 : CornerProof.Search := .done
def c4425 : Cut := ⟨4425,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-6458161865649292),(-9518938776799475,-8159090380113836),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4425 : AnnotatedLeaf := [⟨⟨16677031669142379,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨9528565769920766,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨4598025263094058,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨5124982015420904,[0, 9, 6, 2, 7, 1, 3, 5, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨36128989320349827,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.rotate 4 .terminal)⟩]
def t4425 : CornerProof.Search := .done
def c4426 : Cut := ⟨4426,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-10878787173485114,-9518938776799475),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4426 : AnnotatedLeaf := [⟨⟨16677031669142379,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9528565769920766,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4598025263094058,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5124982015420904,[0, 9, 6, 2, 7, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨36128989320349827,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4426 : CornerProof.Search := .done
def cuts : List Cut := [c4276,c4319,c4336,c4373,c4382,c4388,c4395,c4404,c4405,c4407,c4408,c4410,c4414,c4417,c4421,c4422,c4425,c4426]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4276,t4276,c4276.box),(f4319,t4319,c4319.box),(f4336,t4336,c4336.box),(f4373,t4373,c4373.box),(f4382,t4382,c4382.box),(f4388,t4388,c4388.box),(f4395,t4395,c4395.box),(f4404,t4404,c4404.box),(f4405,t4405,c4405.box),(f4407,t4407,c4407.box),(f4408,t4408,c4408.box),(f4410,t4410,c4410.box),(f4414,t4414,c4414.box),(f4417,t4417,c4417.box),(f4421,t4421,c4421.box),(f4422,t4422,c4422.box),(f4425,t4425,c4425.box),(f4426,t4426,c4426.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4276 : FifthStrict.CornerKernel.rawCheck f4276 t4276 c4276.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4276 : StrictCut c4276 := physical c4276 f4276 t4276 check4276
theorem check4319 : FifthStrict.CornerKernel.rawCheck f4319 t4319 c4319.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4319 : StrictCut c4319 := physical c4319 f4319 t4319 check4319
theorem check4336 : FifthStrict.CornerKernel.rawCheck f4336 t4336 c4336.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4336 : StrictCut c4336 := physical c4336 f4336 t4336 check4336
theorem check4373 : FifthStrict.CornerKernel.rawCheck f4373 t4373 c4373.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4373 : StrictCut c4373 := physical c4373 f4373 t4373 check4373
theorem check4382 : FifthStrict.CornerKernel.rawCheck f4382 t4382 c4382.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4382 : StrictCut c4382 := physical c4382 f4382 t4382 check4382
theorem check4388 : FifthStrict.CornerKernel.rawCheck f4388 t4388 c4388.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4388 : StrictCut c4388 := physical c4388 f4388 t4388 check4388
theorem check4395 : FifthStrict.CornerKernel.rawCheck f4395 t4395 c4395.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4395 : StrictCut c4395 := physical c4395 f4395 t4395 check4395
theorem check4404 : FifthStrict.CornerKernel.rawCheck f4404 t4404 c4404.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4404 : StrictCut c4404 := physical c4404 f4404 t4404 check4404
theorem check4405 : FifthStrict.CornerKernel.rawCheck f4405 t4405 c4405.box = true := check_of_batch batchCheckOK 8 rfl
theorem area4405 : StrictCut c4405 := physical c4405 f4405 t4405 check4405
theorem check4407 : FifthStrict.CornerKernel.rawCheck f4407 t4407 c4407.box = true := check_of_batch batchCheckOK 9 rfl
theorem area4407 : StrictCut c4407 := physical c4407 f4407 t4407 check4407
theorem check4408 : FifthStrict.CornerKernel.rawCheck f4408 t4408 c4408.box = true := check_of_batch batchCheckOK 10 rfl
theorem area4408 : StrictCut c4408 := physical c4408 f4408 t4408 check4408
theorem check4410 : FifthStrict.CornerKernel.rawCheck f4410 t4410 c4410.box = true := check_of_batch batchCheckOK 11 rfl
theorem area4410 : StrictCut c4410 := physical c4410 f4410 t4410 check4410
theorem check4414 : FifthStrict.CornerKernel.rawCheck f4414 t4414 c4414.box = true := check_of_batch batchCheckOK 12 rfl
theorem area4414 : StrictCut c4414 := physical c4414 f4414 t4414 check4414
theorem check4417 : FifthStrict.CornerKernel.rawCheck f4417 t4417 c4417.box = true := check_of_batch batchCheckOK 13 rfl
theorem area4417 : StrictCut c4417 := physical c4417 f4417 t4417 check4417
theorem check4421 : FifthStrict.CornerKernel.rawCheck f4421 t4421 c4421.box = true := check_of_batch batchCheckOK 14 rfl
theorem area4421 : StrictCut c4421 := physical c4421 f4421 t4421 check4421
theorem check4422 : FifthStrict.CornerKernel.rawCheck f4422 t4422 c4422.box = true := check_of_batch batchCheckOK 15 rfl
theorem area4422 : StrictCut c4422 := physical c4422 f4422 t4422 check4422
theorem check4425 : FifthStrict.CornerKernel.rawCheck f4425 t4425 c4425.box = true := check_of_batch batchCheckOK 16 rfl
theorem area4425 : StrictCut c4425 := physical c4425 f4425 t4425 check4425
theorem check4426 : FifthStrict.CornerKernel.rawCheck f4426 t4426 c4426.box = true := check_of_batch batchCheckOK 17 rfl
theorem area4426 : StrictCut c4426 := physical c4426 f4426 t4426 check4426
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4276
  · exact area4319
  · exact area4336
  · exact area4373
  · exact area4382
  · exact area4388
  · exact area4395
  · exact area4404
  · exact area4405
  · exact area4407
  · exact area4408
  · exact area4410
  · exact area4414
  · exact area4417
  · exact area4421
  · exact area4422
  · exact area4425
  · exact area4426
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0601
