import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0210
def c4714 : Cut := ⟨4714,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(10878787173485113,13598483966856391),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]⟩
def f4714 : AnnotatedLeaf := [⟨⟨23883069327865854,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨14949005207489969,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨33225519502572111,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t4714 : CornerProof.Search := .done
def c4716 : Cut := ⟨4716,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]⟩
def f4716 : AnnotatedLeaf := [⟨⟨16613855478477033,[0, 9, 8, 3, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨23425126792682718,[0, 9, 2, 10, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨32018611766768183,[0, 9, 8, 10, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t4716 : CornerProof.Search := .done
def c4720 : Cut := ⟨4720,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(10878787173485113,13598483966856391),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f4720 : AnnotatedLeaf := [⟨⟨3861353966647740,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20675667042439638,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨47520573028840557,[0, 9, 8, 10, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t4720 : CornerProof.Search := .done
def c4721 : Cut := ⟨4721,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(10878787173485113,13598483966856391),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(0,2152720621883097)]⟩
def f4721 : AnnotatedLeaf := [⟨⟨15980560884143263,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨22804987104774106,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨33272046049010566,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t4721 : CornerProof.Search := .done
def c4723 : Cut := ⟨4723,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(0,2719696793371278),(0,2152720621883097)]⟩
def f4723 : AnnotatedLeaf := [⟨⟨3861353966647740,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20675667042439638,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨47520573028840557,[0, 9, 8, 10, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 8 true) (.cut 0 4 true (.side 8 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t4723 : CornerProof.Search := .done
def c4724 : Cut := ⟨4724,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f4724 : AnnotatedLeaf := [⟨⟨3861353966647740,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20675667042439638,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨47520573028840557,[0, 9, 8, 10, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t4724 : CornerProof.Search := .done
def c4731 : Cut := ⟨4731,[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8072702332061613,8610882487532388),(13598483966856391,16318180760227669),(9687242798473936,10225422953944710),(2719696793371278,5439393586742556),(99012178239695,2152720621883097)]⟩
def f4731 : AnnotatedLeaf := [⟨⟨26403379590520358,[0, 9, 2, 8, 3, 1, 11, 6, 4]⟩,(.rotate 8 .terminal)⟩,⟨⟨944499742655440,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨44709714704752136,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t4731 : CornerProof.Search := .done
def c4742 : Cut := ⟨4742,[(1179039625338073,1768559438007109),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8341792409797000,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f4742 : AnnotatedLeaf := [⟨⟨14271119989922237,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨7516486737263898,[0, 8, 5, 10, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 8 true) (.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨50269987310741799,[0, 9, 8, 10, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t4742 : CornerProof.Search := .done
def c4745 : Cut := ⟨4745,[(1768559438007109,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8341792409797000,8610882487532388),(10878787173485113,12238635570170752),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f4745 : AnnotatedLeaf := [⟨⟨14271119989922237,[0, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨7516486737263898,[0, 8, 5, 10, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 8 true) (.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨50269987310741799,[0, 9, 8, 10, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t4745 : CornerProof.Search := .done
def c4748 : Cut := ⟨4748,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f4748 : AnnotatedLeaf := [⟨⟨23005220193631168,[12, 0, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨38307789965795039,[9, 6, 2, 7, 1, 3, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10744583878501728,[9, 6, 2, 7, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t4748 : CornerProof.Search := .done
def c4751 : Cut := ⟨4751,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f4751 : AnnotatedLeaf := [⟨⟨3675677039194718,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19883694348217352,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨48498222650515865,[0, 6, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩]
def t4751 : CornerProof.Search := .done
def c4754 : Cut := ⟨4754,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f4754 : AnnotatedLeaf := [⟨⟨32095306731423323,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7567524922515705,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨32394762383988906,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t4754 : CornerProof.Search := .done
def c4760 : Cut := ⟨4760,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f4760 : AnnotatedLeaf := [⟨⟨30561742797151517,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10156186116326805,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨31339665124449612,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t4760 : CornerProof.Search := .done
def c4762 : Cut := ⟨4762,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f4762 : AnnotatedLeaf := [⟨⟨32095306731423323,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7567524922515705,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨32394762383988906,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t4762 : CornerProof.Search := .done
def c4763 : Cut := ⟨4763,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f4763 : AnnotatedLeaf := [⟨⟨34901404367003254,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨21189949585078109,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15966240085846571,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t4763 : CornerProof.Search := .done
def c4765 : Cut := ⟨4765,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f4765 : AnnotatedLeaf := [⟨⟨18854369127380903,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨41522099846167654,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11681125064379378,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4765 : CornerProof.Search := .done
def c4766 : Cut := ⟨4766,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f4766 : AnnotatedLeaf := [⟨⟨2815753313218726,[12, 0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24401005094581385,[12, 0, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨44840835630127824,[9, 6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t4766 : CornerProof.Search := .done
def c4789 : Cut := ⟨4789,[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(-2719696793371279,0),(4305441243766194,5381801554707742),(-2719696793371279,0),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f4789 : AnnotatedLeaf := [⟨⟨22659191821835662,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11558041326275372,[0, 8, 10, 1, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨37840360889816901,[0, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t4789 : CornerProof.Search := .done
def cuts : List Cut := [c4714,c4716,c4720,c4721,c4723,c4724,c4731,c4742,c4745,c4748,c4751,c4754,c4760,c4762,c4763,c4765,c4766,c4789]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4714,t4714,c4714.box),(f4716,t4716,c4716.box),(f4720,t4720,c4720.box),(f4721,t4721,c4721.box),(f4723,t4723,c4723.box),(f4724,t4724,c4724.box),(f4731,t4731,c4731.box),(f4742,t4742,c4742.box),(f4745,t4745,c4745.box),(f4748,t4748,c4748.box),(f4751,t4751,c4751.box),(f4754,t4754,c4754.box),(f4760,t4760,c4760.box),(f4762,t4762,c4762.box),(f4763,t4763,c4763.box),(f4765,t4765,c4765.box),(f4766,t4766,c4766.box),(f4789,t4789,c4789.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4714 : FifthStrict.CornerKernel.rawCheck f4714 t4714 c4714.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4714 : StrictCut c4714 := physical c4714 f4714 t4714 check4714
theorem check4716 : FifthStrict.CornerKernel.rawCheck f4716 t4716 c4716.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4716 : StrictCut c4716 := physical c4716 f4716 t4716 check4716
theorem check4720 : FifthStrict.CornerKernel.rawCheck f4720 t4720 c4720.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4720 : StrictCut c4720 := physical c4720 f4720 t4720 check4720
theorem check4721 : FifthStrict.CornerKernel.rawCheck f4721 t4721 c4721.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4721 : StrictCut c4721 := physical c4721 f4721 t4721 check4721
theorem check4723 : FifthStrict.CornerKernel.rawCheck f4723 t4723 c4723.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4723 : StrictCut c4723 := physical c4723 f4723 t4723 check4723
theorem check4724 : FifthStrict.CornerKernel.rawCheck f4724 t4724 c4724.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4724 : StrictCut c4724 := physical c4724 f4724 t4724 check4724
theorem check4731 : FifthStrict.CornerKernel.rawCheck f4731 t4731 c4731.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4731 : StrictCut c4731 := physical c4731 f4731 t4731 check4731
theorem check4742 : FifthStrict.CornerKernel.rawCheck f4742 t4742 c4742.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4742 : StrictCut c4742 := physical c4742 f4742 t4742 check4742
theorem check4745 : FifthStrict.CornerKernel.rawCheck f4745 t4745 c4745.box = true := check_of_batch batchCheckOK 8 rfl
theorem area4745 : StrictCut c4745 := physical c4745 f4745 t4745 check4745
theorem check4748 : FifthStrict.CornerKernel.rawCheck f4748 t4748 c4748.box = true := check_of_batch batchCheckOK 9 rfl
theorem area4748 : StrictCut c4748 := physical c4748 f4748 t4748 check4748
theorem check4751 : FifthStrict.CornerKernel.rawCheck f4751 t4751 c4751.box = true := check_of_batch batchCheckOK 10 rfl
theorem area4751 : StrictCut c4751 := physical c4751 f4751 t4751 check4751
theorem check4754 : FifthStrict.CornerKernel.rawCheck f4754 t4754 c4754.box = true := check_of_batch batchCheckOK 11 rfl
theorem area4754 : StrictCut c4754 := physical c4754 f4754 t4754 check4754
theorem check4760 : FifthStrict.CornerKernel.rawCheck f4760 t4760 c4760.box = true := check_of_batch batchCheckOK 12 rfl
theorem area4760 : StrictCut c4760 := physical c4760 f4760 t4760 check4760
theorem check4762 : FifthStrict.CornerKernel.rawCheck f4762 t4762 c4762.box = true := check_of_batch batchCheckOK 13 rfl
theorem area4762 : StrictCut c4762 := physical c4762 f4762 t4762 check4762
theorem check4763 : FifthStrict.CornerKernel.rawCheck f4763 t4763 c4763.box = true := check_of_batch batchCheckOK 14 rfl
theorem area4763 : StrictCut c4763 := physical c4763 f4763 t4763 check4763
theorem check4765 : FifthStrict.CornerKernel.rawCheck f4765 t4765 c4765.box = true := check_of_batch batchCheckOK 15 rfl
theorem area4765 : StrictCut c4765 := physical c4765 f4765 t4765 check4765
theorem check4766 : FifthStrict.CornerKernel.rawCheck f4766 t4766 c4766.box = true := check_of_batch batchCheckOK 16 rfl
theorem area4766 : StrictCut c4766 := physical c4766 f4766 t4766 check4766
theorem check4789 : FifthStrict.CornerKernel.rawCheck f4789 t4789 c4789.box = true := check_of_batch batchCheckOK 17 rfl
theorem area4789 : StrictCut c4789 := physical c4789 f4789 t4789 check4789
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4714
  · exact area4716
  · exact area4720
  · exact area4721
  · exact area4723
  · exact area4724
  · exact area4731
  · exact area4742
  · exact area4745
  · exact area4748
  · exact area4751
  · exact area4754
  · exact area4760
  · exact area4762
  · exact area4763
  · exact area4765
  · exact area4766
  · exact area4789
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0210
