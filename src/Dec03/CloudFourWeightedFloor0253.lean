import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0253
def c10048 : Cut := ⟨10048,[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f10048 : AnnotatedLeaf := [⟨⟨12119302609980405,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨16003629474356159,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨43934661953591370,[9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t10048 : CornerProof.Search := .done
def c10051 : Cut := ⟨10051,[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f10051 : AnnotatedLeaf := [⟨⟨12119302609980405,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨16003629474356159,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨43934661953591370,[9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t10051 : CornerProof.Search := .done
def c10055 : Cut := ⟨10055,[(2358079250676146,4716158501352293),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10055 : AnnotatedLeaf := [⟨⟨25237520334673404,[0, 9, 2, 3, 10, 1, 11, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17872643279668464,[7, 0, 9, 8, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28947430423586067,[7, 0, 9, 8, 5, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩]
def t10055 : CornerProof.Search := .done
def c10058 : Cut := ⟨10058,[(2358079250676146,4716158501352293),(126451999817508369,127336279536511924),(0,3537118876014220),(-14958332363542032,-13598483966856393),(7265432098855452,7534522176590839),(-16318180760227671,-14958332363542032),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(3205118900503273,4305441243766194)]⟩
def f10058 : AnnotatedLeaf := [⟨⟨12119302609980405,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16003629474356159,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨43934661953591370,[9, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t10058 : CornerProof.Search := .done
def c10066 : Cut := ⟨10066,[(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(0,2152720621883097)]⟩
def f10066 : AnnotatedLeaf := [⟨⟨29323073045108581,[9, 8, 1, 4, 7, 12, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3140437262765818,[9, 8, 10, 1, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨39594083730053535,[9, 2, 1, 4, 7, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t10066 : CornerProof.Search := .done
def c10076 : Cut := ⟨10076,[(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(0,679924198342819),(8610882487532388,9671949294715328),(-4759469388399738,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(1143099333963537,2152720621883097)]⟩
def f10076 : AnnotatedLeaf := [⟨⟨23176746067473831,[0, 9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨19120074731981923,[0, 9, 8, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29760773238472181,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t10076 : CornerProof.Search := .done
def c10083 : Cut := ⟨10083,[(4716158501352293,7074237752028440),(129104838974519034,130873398412526144),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f10083 : AnnotatedLeaf := [⟨⟨4611077852333707,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10982127202880320,[0, 2, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨56464388982713907,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t10083 : CornerProof.Search := .done
def c10084 : Cut := ⟨10084,[(4716158501352293,7074237752028440),(129104838974519034,130873398412526144),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f10084 : AnnotatedLeaf := [⟨⟨43817253211603756,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨16126034702028669,[0, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12114306124295509,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t10084 : CornerProof.Search := .done
def c10093 : Cut := ⟨10093,[(4716158501352293,7074237752028440),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10093 : AnnotatedLeaf := [⟨⟨18009012780788401,[4, 7, 12, 9, 2, 1, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨21995284351308412,[4, 7, 0, 9, 8, 1, 11, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨32053296905831122,[4, 7, 0, 9, 8, 10, 1, 6]⟩,(.rotate 7 .terminal)⟩]
def t10093 : CornerProof.Search := .done
def c10094 : Cut := ⟨10094,[(4716158501352293,7074237752028440),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f10094 : AnnotatedLeaf := [⟨⟨29006873110808557,[4, 7, 12, 9, 8, 1, 11, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨18505785832478814,[9, 2, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨24544935094640564,[9, 2, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t10094 : CornerProof.Search := .done
def c10096 : Cut := ⟨10096,[(4716158501352293,7074237752028440),(129104838974519034,130873398412526144),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f10096 : AnnotatedLeaf := [⟨⟨42871391048721999,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17932682819942370,[0, 9, 2, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11253520169263566,[0, 9, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t10096 : CornerProof.Search := .done
def c10102 : Cut := ⟨10102,[(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(0,3537118876014220),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f10102 : AnnotatedLeaf := [⟨⟨14437831373062308,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19402798702372837,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38216963962492790,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t10102 : CornerProof.Search := .done
def c10104 : Cut := ⟨10104,[(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(3537118876014220,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f10104 : AnnotatedLeaf := [⟨⟨33628297424839795,[0, 8, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21048831344395885,[0, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17380465268692255,[0, 9, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t10104 : CornerProof.Search := .done
def c10105 : Cut := ⟨10105,[(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(3537118876014220,7074237752028440),(-1359848396685640,0),(6458161865649291,6996342021120065),(-2719696793371279,0),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10105 : AnnotatedLeaf := [⟨⟨2531468880442656,[4, 12, 0, 8, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16831720228124702,[0, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨52694404929360577,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t10105 : CornerProof.Search := .done
def c10108 : Cut := ⟨10108,[(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(7074237752028440,10611356628042660),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f10108 : AnnotatedLeaf := [⟨⟨7285127961321809,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27142237957255561,[8, 10, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨37630228119350564,[8, 1, 11, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t10108 : CornerProof.Search := .done
def c10111 : Cut := ⟨10111,[(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(7074237752028440,10611356628042660),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f10111 : AnnotatedLeaf := [⟨⟨2100359394714684,[0, 2, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨16788826881241435,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨53168407761971816,[0, 9, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t10111 : CornerProof.Search := .done
def c10116 : Cut := ⟨10116,[(4716158501352293,9432317002704587),(130873398412526144,131757678131529699),(10611356628042660,14148475504056880),(-1359848396685640,0),(6458161865649291,6996342021120065),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f10116 : AnnotatedLeaf := [⟨⟨2100359394714684,[0, 2, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨16788826881241435,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨53168407761971816,[0, 9, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t10116 : CornerProof.Search := .done
def c10119 : Cut := ⟨10119,[(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(14958332363542030,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-679924198342820,0),(1076360310941548,2152720621883097)]⟩
def f10119 : AnnotatedLeaf := [⟨⟨20602642703117454,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34845435253313521,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16609516081496959,[4, 0, 9, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t10119 : CornerProof.Search := .done
def cuts : List Cut := [c10048,c10051,c10055,c10058,c10066,c10076,c10083,c10084,c10093,c10094,c10096,c10102,c10104,c10105,c10108,c10111,c10116,c10119]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10048,t10048,c10048.box),(f10051,t10051,c10051.box),(f10055,t10055,c10055.box),(f10058,t10058,c10058.box),(f10066,t10066,c10066.box),(f10076,t10076,c10076.box),(f10083,t10083,c10083.box),(f10084,t10084,c10084.box),(f10093,t10093,c10093.box),(f10094,t10094,c10094.box),(f10096,t10096,c10096.box),(f10102,t10102,c10102.box),(f10104,t10104,c10104.box),(f10105,t10105,c10105.box),(f10108,t10108,c10108.box),(f10111,t10111,c10111.box),(f10116,t10116,c10116.box),(f10119,t10119,c10119.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10048 : FifthStrict.CornerKernel.rawCheck f10048 t10048 c10048.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10048 : StrictCut c10048 := physical c10048 f10048 t10048 check10048
theorem check10051 : FifthStrict.CornerKernel.rawCheck f10051 t10051 c10051.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10051 : StrictCut c10051 := physical c10051 f10051 t10051 check10051
theorem check10055 : FifthStrict.CornerKernel.rawCheck f10055 t10055 c10055.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10055 : StrictCut c10055 := physical c10055 f10055 t10055 check10055
theorem check10058 : FifthStrict.CornerKernel.rawCheck f10058 t10058 c10058.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10058 : StrictCut c10058 := physical c10058 f10058 t10058 check10058
theorem check10066 : FifthStrict.CornerKernel.rawCheck f10066 t10066 c10066.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10066 : StrictCut c10066 := physical c10066 f10066 t10066 check10066
theorem check10076 : FifthStrict.CornerKernel.rawCheck f10076 t10076 c10076.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10076 : StrictCut c10076 := physical c10076 f10076 t10076 check10076
theorem check10083 : FifthStrict.CornerKernel.rawCheck f10083 t10083 c10083.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10083 : StrictCut c10083 := physical c10083 f10083 t10083 check10083
theorem check10084 : FifthStrict.CornerKernel.rawCheck f10084 t10084 c10084.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10084 : StrictCut c10084 := physical c10084 f10084 t10084 check10084
theorem check10093 : FifthStrict.CornerKernel.rawCheck f10093 t10093 c10093.box = true := check_of_batch batchCheckOK 8 rfl
theorem area10093 : StrictCut c10093 := physical c10093 f10093 t10093 check10093
theorem check10094 : FifthStrict.CornerKernel.rawCheck f10094 t10094 c10094.box = true := check_of_batch batchCheckOK 9 rfl
theorem area10094 : StrictCut c10094 := physical c10094 f10094 t10094 check10094
theorem check10096 : FifthStrict.CornerKernel.rawCheck f10096 t10096 c10096.box = true := check_of_batch batchCheckOK 10 rfl
theorem area10096 : StrictCut c10096 := physical c10096 f10096 t10096 check10096
theorem check10102 : FifthStrict.CornerKernel.rawCheck f10102 t10102 c10102.box = true := check_of_batch batchCheckOK 11 rfl
theorem area10102 : StrictCut c10102 := physical c10102 f10102 t10102 check10102
theorem check10104 : FifthStrict.CornerKernel.rawCheck f10104 t10104 c10104.box = true := check_of_batch batchCheckOK 12 rfl
theorem area10104 : StrictCut c10104 := physical c10104 f10104 t10104 check10104
theorem check10105 : FifthStrict.CornerKernel.rawCheck f10105 t10105 c10105.box = true := check_of_batch batchCheckOK 13 rfl
theorem area10105 : StrictCut c10105 := physical c10105 f10105 t10105 check10105
theorem check10108 : FifthStrict.CornerKernel.rawCheck f10108 t10108 c10108.box = true := check_of_batch batchCheckOK 14 rfl
theorem area10108 : StrictCut c10108 := physical c10108 f10108 t10108 check10108
theorem check10111 : FifthStrict.CornerKernel.rawCheck f10111 t10111 c10111.box = true := check_of_batch batchCheckOK 15 rfl
theorem area10111 : StrictCut c10111 := physical c10111 f10111 t10111 check10111
theorem check10116 : FifthStrict.CornerKernel.rawCheck f10116 t10116 c10116.box = true := check_of_batch batchCheckOK 16 rfl
theorem area10116 : StrictCut c10116 := physical c10116 f10116 t10116 check10116
theorem check10119 : FifthStrict.CornerKernel.rawCheck f10119 t10119 c10119.box = true := check_of_batch batchCheckOK 17 rfl
theorem area10119 : StrictCut c10119 := physical c10119 f10119 t10119 check10119
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10048
  · exact area10051
  · exact area10055
  · exact area10058
  · exact area10066
  · exact area10076
  · exact area10083
  · exact area10084
  · exact area10093
  · exact area10094
  · exact area10096
  · exact area10102
  · exact area10104
  · exact area10105
  · exact area10108
  · exact area10111
  · exact area10116
  · exact area10119
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0253
