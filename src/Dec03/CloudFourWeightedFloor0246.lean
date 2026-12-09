import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0246
def c9173 : Cut := ⟨9173,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f9173 : AnnotatedLeaf := [⟨⟨1627693787570412,[0, 2, 8, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨5828760254891014,[0, 2, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨64601139995466509,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t9173 : CornerProof.Search := .done
def c9178 : Cut := ⟨9178,[(0,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f9178 : AnnotatedLeaf := [⟨⟨1627693787570412,[0, 2, 8, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5828760254891014,[0, 2, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨64601139995466509,[4, 7, 12, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t9178 : CornerProof.Search := .done
def c9179 : Cut := ⟨9179,[(0,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-2719696793371279,0),(515293943028387,2152720621883097)]⟩
def f9179 : AnnotatedLeaf := [⟨⟨6903127885127037,[0, 9, 2, 8, 10, 1, 4, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨11946604408135119,[0, 9, 2, 8, 5, 10, 1, 11, 4, 7]⟩,(.cut 3 8 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨53207861744665779,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩]
def t9179 : CornerProof.Search := .done
def c9219 : Cut := ⟨9219,[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9219 : AnnotatedLeaf := [⟨⟨32359259214723687,[0, 9, 7, 8, 3, 11, 6]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨32729675528273704,[0, 9, 7, 8, 10, 3, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨6968659294930544,[0, 9, 8, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩]
def t9219 : CornerProof.Search := .done
def c9234 : Cut := ⟨9234,[(66026219018932111,70742377520284405),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-4683688128117906),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9234 : AnnotatedLeaf := [⟨⟨31150722722289645,[0, 9, 7, 8, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨8996261128138816,[0, 9, 7, 8, 1, 3, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨31910610187499474,[0, 8, 1, 3, 6, 12]⟩,(.rotate 2 .terminal)⟩]
def t9234 : CornerProof.Search := .done
def c9236 : Cut := ⟨9236,[(66026219018932111,70742377520284405),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4774745147975815),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9236 : AnnotatedLeaf := [⟨⟨31150722722289645,[0, 9, 7, 8, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨8996261128138816,[0, 9, 7, 8, 1, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨31910610187499474,[0, 8, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t9236 : CornerProof.Search := .done
def c9250 : Cut := ⟨9250,[(70742377520284405,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9250 : AnnotatedLeaf := [⟨⟨41977476386544030,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13990614331966579,[8, 1, 3, 6, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨16089503319417326,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9250 : CornerProof.Search := .done
def c9313 : Cut := ⟨9313,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(-8610882487532389,-6458161865649292),(-18527934404841835,-18357953355256130),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f9313 : AnnotatedLeaf := [⟨⟨4204296309062460,[4, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9849739023947478,[4, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨58003558704917996,[4, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9313 : CornerProof.Search := .done
def c9316 : Cut := ⟨9316,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-8610882487532389,-6458161865649292),(-18527934404841835,-18357953355256130),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f9316 : AnnotatedLeaf := [⟨⟨4204296309062460,[4, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9849739023947478,[4, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨58003558704917996,[4, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9316 : CornerProof.Search := .done
def c9327 : Cut := ⟨9327,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9327 : AnnotatedLeaf := [⟨⟨7908596133614221,[2, 10, 1, 11, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨45111975242010431,[6, 2, 7, 10, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19037022662303282,[6, 2, 7, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t9327 : CornerProof.Search := .done
def c9329 : Cut := ⟨9329,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9329 : AnnotatedLeaf := [⟨⟨2163151895368809,[6, 2, 10, 1, 11, 3, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨21878342658405011,[4, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨48016099484154114,[2, 7, 10, 1, 11, 8, 5, 4, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t9329 : CornerProof.Search := .done
def c9330 : Cut := ⟨9330,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,-638732925071000)]⟩
def f9330 : AnnotatedLeaf := [⟨⟨11924963651073047,[4, 0, 9, 6, 2, 1, 11, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32355979185399060,[4, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨27776651201455827,[4, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9330 : CornerProof.Search := .done
def c9331 : Cut := ⟨9331,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f9331 : AnnotatedLeaf := [⟨⟨51631713564356864,[6, 2, 10, 1, 11, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4334631414822988,[4, 9, 6, 2, 10, 1, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16091249058748083,[6, 2, 7, 1, 11, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t9331 : CornerProof.Search := .done
def c9336 : Cut := ⟨9336,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,-2172257597354600)]⟩
def f9336 : AnnotatedLeaf := [⟨⟨15090647003701468,[4, 9, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨13438615043168805,[4, 0, 9, 6, 2, 10, 1, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43528331991057662,[4, 0, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t9336 : CornerProof.Search := .done
def c9337 : Cut := ⟨9337,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]⟩
def f9337 : AnnotatedLeaf := [⟨⟨51631713564356864,[6, 2, 10, 1, 11, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4334631414822988,[4, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16091249058748083,[6, 2, 7, 1, 11, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t9337 : CornerProof.Search := .done
def c9338 : Cut := ⟨9338,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f9338 : AnnotatedLeaf := [⟨⟨51631713564356864,[6, 2, 10, 1, 11, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4334631414822988,[4, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16091249058748083,[6, 2, 7, 1, 11, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t9338 : CornerProof.Search := .done
def c9339 : Cut := ⟨9339,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-6333064117791926,-4305441243766195)]⟩
def f9339 : AnnotatedLeaf := [⟨⟨51631713564356864,[6, 2, 10, 1, 11, 3, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨4334631414822988,[4, 9, 6, 2, 10, 1, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨16091249058748083,[6, 2, 7, 1, 11, 5, 4, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩]
def t9339 : CornerProof.Search := .done
def c9340 : Cut := ⟨9340,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,-2571791015561057)]⟩
def f9340 : AnnotatedLeaf := [⟨⟨15352648343565780,[6, 2, 1, 11, 5, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨14199869801225504,[6, 2, 10, 1, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨42505075893136651,[6, 2, 7, 10, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t9340 : CornerProof.Search := .done
def cuts : List Cut := [c9173,c9178,c9179,c9219,c9234,c9236,c9250,c9313,c9316,c9327,c9329,c9330,c9331,c9336,c9337,c9338,c9339,c9340]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9173,t9173,c9173.box),(f9178,t9178,c9178.box),(f9179,t9179,c9179.box),(f9219,t9219,c9219.box),(f9234,t9234,c9234.box),(f9236,t9236,c9236.box),(f9250,t9250,c9250.box),(f9313,t9313,c9313.box),(f9316,t9316,c9316.box),(f9327,t9327,c9327.box),(f9329,t9329,c9329.box),(f9330,t9330,c9330.box),(f9331,t9331,c9331.box),(f9336,t9336,c9336.box),(f9337,t9337,c9337.box),(f9338,t9338,c9338.box),(f9339,t9339,c9339.box),(f9340,t9340,c9340.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9173 : FifthStrict.CornerKernel.rawCheck f9173 t9173 c9173.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9173 : StrictCut c9173 := physical c9173 f9173 t9173 check9173
theorem check9178 : FifthStrict.CornerKernel.rawCheck f9178 t9178 c9178.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9178 : StrictCut c9178 := physical c9178 f9178 t9178 check9178
theorem check9179 : FifthStrict.CornerKernel.rawCheck f9179 t9179 c9179.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9179 : StrictCut c9179 := physical c9179 f9179 t9179 check9179
theorem check9219 : FifthStrict.CornerKernel.rawCheck f9219 t9219 c9219.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9219 : StrictCut c9219 := physical c9219 f9219 t9219 check9219
theorem check9234 : FifthStrict.CornerKernel.rawCheck f9234 t9234 c9234.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9234 : StrictCut c9234 := physical c9234 f9234 t9234 check9234
theorem check9236 : FifthStrict.CornerKernel.rawCheck f9236 t9236 c9236.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9236 : StrictCut c9236 := physical c9236 f9236 t9236 check9236
theorem check9250 : FifthStrict.CornerKernel.rawCheck f9250 t9250 c9250.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9250 : StrictCut c9250 := physical c9250 f9250 t9250 check9250
theorem check9313 : FifthStrict.CornerKernel.rawCheck f9313 t9313 c9313.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9313 : StrictCut c9313 := physical c9313 f9313 t9313 check9313
theorem check9316 : FifthStrict.CornerKernel.rawCheck f9316 t9316 c9316.box = true := check_of_batch batchCheckOK 8 rfl
theorem area9316 : StrictCut c9316 := physical c9316 f9316 t9316 check9316
theorem check9327 : FifthStrict.CornerKernel.rawCheck f9327 t9327 c9327.box = true := check_of_batch batchCheckOK 9 rfl
theorem area9327 : StrictCut c9327 := physical c9327 f9327 t9327 check9327
theorem check9329 : FifthStrict.CornerKernel.rawCheck f9329 t9329 c9329.box = true := check_of_batch batchCheckOK 10 rfl
theorem area9329 : StrictCut c9329 := physical c9329 f9329 t9329 check9329
theorem check9330 : FifthStrict.CornerKernel.rawCheck f9330 t9330 c9330.box = true := check_of_batch batchCheckOK 11 rfl
theorem area9330 : StrictCut c9330 := physical c9330 f9330 t9330 check9330
theorem check9331 : FifthStrict.CornerKernel.rawCheck f9331 t9331 c9331.box = true := check_of_batch batchCheckOK 12 rfl
theorem area9331 : StrictCut c9331 := physical c9331 f9331 t9331 check9331
theorem check9336 : FifthStrict.CornerKernel.rawCheck f9336 t9336 c9336.box = true := check_of_batch batchCheckOK 13 rfl
theorem area9336 : StrictCut c9336 := physical c9336 f9336 t9336 check9336
theorem check9337 : FifthStrict.CornerKernel.rawCheck f9337 t9337 c9337.box = true := check_of_batch batchCheckOK 14 rfl
theorem area9337 : StrictCut c9337 := physical c9337 f9337 t9337 check9337
theorem check9338 : FifthStrict.CornerKernel.rawCheck f9338 t9338 c9338.box = true := check_of_batch batchCheckOK 15 rfl
theorem area9338 : StrictCut c9338 := physical c9338 f9338 t9338 check9338
theorem check9339 : FifthStrict.CornerKernel.rawCheck f9339 t9339 c9339.box = true := check_of_batch batchCheckOK 16 rfl
theorem area9339 : StrictCut c9339 := physical c9339 f9339 t9339 check9339
theorem check9340 : FifthStrict.CornerKernel.rawCheck f9340 t9340 c9340.box = true := check_of_batch batchCheckOK 17 rfl
theorem area9340 : StrictCut c9340 := physical c9340 f9340 t9340 check9340
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9173
  · exact area9178
  · exact area9179
  · exact area9219
  · exact area9234
  · exact area9236
  · exact area9250
  · exact area9313
  · exact area9316
  · exact area9327
  · exact area9329
  · exact area9330
  · exact area9331
  · exact area9336
  · exact area9337
  · exact area9338
  · exact area9339
  · exact area9340
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0246
