import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0259
def c10851 : Cut := ⟨10851,[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]⟩
def f10851 : AnnotatedLeaf := [⟨⟨26377388488382481,[0, 2, 7, 8, 1, 3, 5, 4, 10]⟩,(.cut 1 3 true (.side 7 true) .terminal (.cut 3 7 true (.side 4 true) .terminal .terminal))⟩,⟨⟨44705288278803554,[0, 11, 2, 7, 8, 1, 3, 5, 4, 10]⟩,(.cut 1 9 true (.side 2 true) (.cut 1 3 true (.side 7 true) .terminal (.cut 3 7 true (.side 4 true) .terminal .terminal)) .terminal)⟩,⟨⟨974917270741900,[0, 6, 7, 9, 1, 3, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t10851 : CornerProof.Search := .done
def c10852 : Cut := ⟨10852,[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(212227132560853208,219301370312881648),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
def f10852 : AnnotatedLeaf := [⟨⟨26100115694106062,[7, 8, 3, 4, 0, 11]⟩,(.rotate 3 .terminal)⟩,⟨⟨31886154808717878,[0, 6, 2, 9, 1, 5, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14071323535103994,[2, 9, 1, 5, 0, 11]⟩,(.rotate 3 .terminal)⟩]
def t10852 : CornerProof.Search := .done
def c10857 : Cut := ⟨10857,[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(219301370312881648,226375608064910089),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f10857 : AnnotatedLeaf := [⟨⟨15469299628895908,[0, 11, 7, 8, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨37768633137675845,[0, 6, 2, 3, 5, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18819661271356181,[0, 11, 7, 3, 5]⟩,.terminal⟩]
def t10857 : CornerProof.Search := .done
def c10858 : Cut := ⟨10858,[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(219301370312881648,226375608064910089),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f10858 : AnnotatedLeaf := [⟨⟨3730673128077394,[0, 6, 7, 8, 3, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33664755862899168,[0, 6, 2, 3, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34662165046951372,[0, 7, 8, 3, 5, 10]⟩,.terminal⟩]
def t10858 : CornerProof.Search := .done
def c10877 : Cut := ⟨10877,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-4457736409917235),(-19037877553598949,-17678029156913310),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f10877 : AnnotatedLeaf := [⟨⟨49685122647733392,[6, 2, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3174807510108440,[6, 2, 10, 1, 12, 5, 0]⟩,.terminal⟩,⟨⟨19197663880086102,[6, 2, 10, 1, 8, 4, 0]⟩,(.rotate 6 .terminal)⟩]
def t10877 : CornerProof.Search := .done
def c10923 : Cut := ⟨10923,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f10923 : AnnotatedLeaf := [⟨⟨17982545161807141,[6, 2, 10, 1, 11, 12, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26237640540588687,[6, 2, 7, 10, 1, 11, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨27837408335532106,[6, 2, 10, 1, 3, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t10923 : CornerProof.Search := .done
def c10929 : Cut := ⟨10929,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f10929 : AnnotatedLeaf := [⟨⟨33262273958395112,[6, 2, 10, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11148233503965423,[4, 9, 6, 2, 1, 11, 3]⟩,(.rotate 3 .terminal)⟩,⟨⟨27647086575567399,[6, 2, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t10929 : CornerProof.Search := .done
def c10934 : Cut := ⟨10934,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(-8610882487532389,-7534522176590841),(-18527934404841835,-18357953355256130),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f10934 : AnnotatedLeaf := [⟨⟨36036442617921768,[4, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17443127128928389,[4, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18578024291077777,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t10934 : CornerProof.Search := .done
def c10937 : Cut := ⟨10937,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18527934404841835,-18357953355256130),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f10937 : AnnotatedLeaf := [⟨⟨36036442617921768,[4, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17443127128928389,[4, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18578024291077777,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t10937 : CornerProof.Search := .done
def c10938 : Cut := ⟨10938,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f10938 : AnnotatedLeaf := [⟨⟨33262273958395112,[6, 2, 10, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11148233503965423,[4, 9, 6, 2, 1, 11, 3]⟩,(.rotate 3 .terminal)⟩,⟨⟨27647086575567399,[6, 2, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t10938 : CornerProof.Search := .done
def c10939 : Cut := ⟨10939,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-19037877553598949,-18357953355256130),(-10763603109415486,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f10939 : AnnotatedLeaf := [⟨⟨33262273958395112,[6, 2, 10, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11148233503965423,[4, 9, 6, 2, 1, 11, 3]⟩,(.rotate 3 .terminal)⟩,⟨⟨27647086575567399,[6, 2, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t10939 : CornerProof.Search := .done
def c10949 : Cut := ⟨10949,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f10949 : AnnotatedLeaf := [⟨⟨40172955713162740,[6, 2, 10, 1, 8, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9528205923824706,[6, 2, 7, 10, 1, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22356432400940488,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t10949 : CornerProof.Search := .done
def c10950 : Cut := ⟨10950,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f10950 : AnnotatedLeaf := [⟨⟨16750833128939817,[0, 9, 6, 2, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18641036476695088,[0, 9, 6, 2, 7, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨36665724432293030,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t10950 : CornerProof.Search := .done
def c10972 : Cut := ⟨10972,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8476337448664696),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f10972 : AnnotatedLeaf := [⟨⟨26814110417392443,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨41009829470832862,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4233654149702630,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10972 : CornerProof.Search := .done
def c10976 : Cut := ⟨10976,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8476337448664696,-8341792409797002),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f10976 : AnnotatedLeaf := [⟨⟨26814110417392443,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨41009829470832862,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4233654149702630,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10976 : CornerProof.Search := .done
def c10981 : Cut := ⟨10981,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f10981 : AnnotatedLeaf := [⟨⟨17040917635794552,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3302562312863168,[2, 7, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨51714114089270214,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10981 : CornerProof.Search := .done
def c10991 : Cut := ⟨10991,[(66026219018932111,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-6458161865649292,-5381801554707744),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f10991 : AnnotatedLeaf := [⟨⟨5967387974917893,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20364743300331929,[0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨45725462762678113,[0, 6, 2, 7, 10, 1, 5]⟩,.terminal⟩]
def t10991 : CornerProof.Search := .done
def c11002 : Cut := ⟨11002,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-131262275027310)]⟩
def f11002 : AnnotatedLeaf := [⟨⟨18446472920983186,[12, 0, 6, 2, 1, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨37551180866633363,[0, 6, 2, 7, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨16059940250311385,[6, 2, 7, 1, 3, 5, 4, 12, 0]⟩,.terminal⟩]
def t11002 : CornerProof.Search := .done
def cuts : List Cut := [c10851,c10852,c10857,c10858,c10877,c10923,c10929,c10934,c10937,c10938,c10939,c10949,c10950,c10972,c10976,c10981,c10991,c11002]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10851,t10851,c10851.box),(f10852,t10852,c10852.box),(f10857,t10857,c10857.box),(f10858,t10858,c10858.box),(f10877,t10877,c10877.box),(f10923,t10923,c10923.box),(f10929,t10929,c10929.box),(f10934,t10934,c10934.box),(f10937,t10937,c10937.box),(f10938,t10938,c10938.box),(f10939,t10939,c10939.box),(f10949,t10949,c10949.box),(f10950,t10950,c10950.box),(f10972,t10972,c10972.box),(f10976,t10976,c10976.box),(f10981,t10981,c10981.box),(f10991,t10991,c10991.box),(f11002,t11002,c11002.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10851 : FifthStrict.CornerKernel.rawCheck f10851 t10851 c10851.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10851 : StrictCut c10851 := physical c10851 f10851 t10851 check10851
theorem check10852 : FifthStrict.CornerKernel.rawCheck f10852 t10852 c10852.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10852 : StrictCut c10852 := physical c10852 f10852 t10852 check10852
theorem check10857 : FifthStrict.CornerKernel.rawCheck f10857 t10857 c10857.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10857 : StrictCut c10857 := physical c10857 f10857 t10857 check10857
theorem check10858 : FifthStrict.CornerKernel.rawCheck f10858 t10858 c10858.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10858 : StrictCut c10858 := physical c10858 f10858 t10858 check10858
theorem check10877 : FifthStrict.CornerKernel.rawCheck f10877 t10877 c10877.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10877 : StrictCut c10877 := physical c10877 f10877 t10877 check10877
theorem check10923 : FifthStrict.CornerKernel.rawCheck f10923 t10923 c10923.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10923 : StrictCut c10923 := physical c10923 f10923 t10923 check10923
theorem check10929 : FifthStrict.CornerKernel.rawCheck f10929 t10929 c10929.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10929 : StrictCut c10929 := physical c10929 f10929 t10929 check10929
theorem check10934 : FifthStrict.CornerKernel.rawCheck f10934 t10934 c10934.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10934 : StrictCut c10934 := physical c10934 f10934 t10934 check10934
theorem check10937 : FifthStrict.CornerKernel.rawCheck f10937 t10937 c10937.box = true := check_of_batch batchCheckOK 8 rfl
theorem area10937 : StrictCut c10937 := physical c10937 f10937 t10937 check10937
theorem check10938 : FifthStrict.CornerKernel.rawCheck f10938 t10938 c10938.box = true := check_of_batch batchCheckOK 9 rfl
theorem area10938 : StrictCut c10938 := physical c10938 f10938 t10938 check10938
theorem check10939 : FifthStrict.CornerKernel.rawCheck f10939 t10939 c10939.box = true := check_of_batch batchCheckOK 10 rfl
theorem area10939 : StrictCut c10939 := physical c10939 f10939 t10939 check10939
theorem check10949 : FifthStrict.CornerKernel.rawCheck f10949 t10949 c10949.box = true := check_of_batch batchCheckOK 11 rfl
theorem area10949 : StrictCut c10949 := physical c10949 f10949 t10949 check10949
theorem check10950 : FifthStrict.CornerKernel.rawCheck f10950 t10950 c10950.box = true := check_of_batch batchCheckOK 12 rfl
theorem area10950 : StrictCut c10950 := physical c10950 f10950 t10950 check10950
theorem check10972 : FifthStrict.CornerKernel.rawCheck f10972 t10972 c10972.box = true := check_of_batch batchCheckOK 13 rfl
theorem area10972 : StrictCut c10972 := physical c10972 f10972 t10972 check10972
theorem check10976 : FifthStrict.CornerKernel.rawCheck f10976 t10976 c10976.box = true := check_of_batch batchCheckOK 14 rfl
theorem area10976 : StrictCut c10976 := physical c10976 f10976 t10976 check10976
theorem check10981 : FifthStrict.CornerKernel.rawCheck f10981 t10981 c10981.box = true := check_of_batch batchCheckOK 15 rfl
theorem area10981 : StrictCut c10981 := physical c10981 f10981 t10981 check10981
theorem check10991 : FifthStrict.CornerKernel.rawCheck f10991 t10991 c10991.box = true := check_of_batch batchCheckOK 16 rfl
theorem area10991 : StrictCut c10991 := physical c10991 f10991 t10991 check10991
theorem check11002 : FifthStrict.CornerKernel.rawCheck f11002 t11002 c11002.box = true := check_of_batch batchCheckOK 17 rfl
theorem area11002 : StrictCut c11002 := physical c11002 f11002 t11002 check11002
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10851
  · exact area10852
  · exact area10857
  · exact area10858
  · exact area10877
  · exact area10923
  · exact area10929
  · exact area10934
  · exact area10937
  · exact area10938
  · exact area10939
  · exact area10949
  · exact area10950
  · exact area10972
  · exact area10976
  · exact area10981
  · exact area10991
  · exact area11002
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0259
