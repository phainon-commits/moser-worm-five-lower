import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0265
def c11610 : Cut := ⟨11610,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f11610 : AnnotatedLeaf := [⟨⟨16331334946076887,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33929978359725002,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21796280732126045,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t11610 : CornerProof.Search := .done
def c11617 : Cut := ⟨11617,[(66026219018932111,70742377520284405),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(-8839014578456656,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-6996342021120067,-6458161865649292),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f11617 : AnnotatedLeaf := [⟨⟨16331334946076887,[0, 9, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨33929978359725002,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21796280732126045,[0, 9, 6, 2, 7, 10, 1, 5]⟩,.terminal⟩]
def t11617 : CornerProof.Search := .done
def c11621 : Cut := ⟨11621,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6458161865649292),(-11898673470999344,-11558711371827934),(-8610882487532389,-8476337448664696),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f11621 : AnnotatedLeaf := [⟨⟨646312014869504,[6, 2, 7, 1, 12, 9]⟩,.terminal⟩,⟨⟨5848614716121848,[12, 9, 6, 2, 1]⟩,.terminal⟩,⟨⟨65562667306936583,[9, 6, 2, 7, 1, 8, 4, 12]⟩,.terminal⟩]
def t11621 : CornerProof.Search := .done
def c11625 : Cut := ⟨11625,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8447426320640813,-6458161865649292),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f11625 : AnnotatedLeaf := [⟨⟨37473390768175139,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13339752974237243,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨21244450295515552,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩]
def t11625 : CornerProof.Search := .done
def c11651 : Cut := ⟨11651,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f11651 : AnnotatedLeaf := [⟨⟨17090945188631507,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨30331582843631597,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24635066005664831,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11651 : CornerProof.Search := .done
def c11660 : Cut := ⟨11660,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f11660 : AnnotatedLeaf := [⟨⟨18886024263500571,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2086803850153479,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨51084765924273885,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11660 : CornerProof.Search := .done
def c11662 : Cut := ⟨11662,[(66026219018932111,70742377520284405),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f11662 : AnnotatedLeaf := [⟨⟨18886024263500571,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2086803850153479,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨51084765924273885,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11662 : CornerProof.Search := .done
def c11678 : Cut := ⟨11678,[(68384298269608258,69563337894946331),(339563412097365133,341331971535372243),(0,3537118876014220),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f11678 : AnnotatedLeaf := [⟨⟨5815385428688852,[0, 2, 7, 11, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩,⟨⟨29854122338338841,[0, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨36388086270900241,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11678 : CornerProof.Search := .done
def c11680 : Cut := ⟨11680,[(68384298269608258,69563337894946331),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f11680 : AnnotatedLeaf := [⟨⟨17838342297477684,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13409853628206390,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨40809398112243861,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t11680 : CornerProof.Search := .done
def c11681 : Cut := ⟨11681,[(68384298269608258,69563337894946331),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f11681 : AnnotatedLeaf := [⟨⟨29358880582579328,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15026351381635711,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27672362073712895,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11681 : CornerProof.Search := .done
def c11683 : Cut := ⟨11683,[(68384298269608258,69563337894946331),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f11683 : AnnotatedLeaf := [⟨⟨5654896809692540,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24526038206776899,[2, 7, 10, 11, 5, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨41876659021458496,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11683 : CornerProof.Search := .done
def c11687 : Cut := ⟨11687,[(68384298269608258,69563337894946331),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f11687 : AnnotatedLeaf := [⟨⟨29358880582579328,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15026351381635711,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27672362073712895,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11687 : CornerProof.Search := .done
def c11688 : Cut := ⟨11688,[(68384298269608258,69563337894946331),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-112450198951828)]⟩
def f11688 : AnnotatedLeaf := [⟨⟨4877064697724257,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17932366270931761,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨49248163069271916,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t11688 : CornerProof.Search := .done
def c11693 : Cut := ⟨11693,[(70742377520284405,73100456770960552),(345311230270888240,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9418152720738551,-9149062643003164),(-5439393586742557,-4079545190056918),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f11693 : AnnotatedLeaf := [⟨⟨2412944300902493,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25906550956021562,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨43738098781003880,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t11693 : CornerProof.Search := .done
def c11698 : Cut := ⟨11698,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f11698 : AnnotatedLeaf := [⟨⟨2412944300902493,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25906550956021562,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨43738098781003880,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t11698 : CornerProof.Search := .done
def c11699 : Cut := ⟨11699,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f11699 : AnnotatedLeaf := [⟨⟨10975634154163523,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨17787966725801865,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨43293993157962547,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t11699 : CornerProof.Search := .done
def c11700 : Cut := ⟨11700,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f11700 : AnnotatedLeaf := [⟨⟨2412944300902493,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25906550956021562,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨43738098781003880,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t11700 : CornerProof.Search := .done
def c11701 : Cut := ⟨11701,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f11701 : AnnotatedLeaf := [⟨⟨22502577762173347,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25113627991362732,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24441388284391855,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11701 : CornerProof.Search := .done
def cuts : List Cut := [c11610,c11617,c11621,c11625,c11651,c11660,c11662,c11678,c11680,c11681,c11683,c11687,c11688,c11693,c11698,c11699,c11700,c11701]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11610,t11610,c11610.box),(f11617,t11617,c11617.box),(f11621,t11621,c11621.box),(f11625,t11625,c11625.box),(f11651,t11651,c11651.box),(f11660,t11660,c11660.box),(f11662,t11662,c11662.box),(f11678,t11678,c11678.box),(f11680,t11680,c11680.box),(f11681,t11681,c11681.box),(f11683,t11683,c11683.box),(f11687,t11687,c11687.box),(f11688,t11688,c11688.box),(f11693,t11693,c11693.box),(f11698,t11698,c11698.box),(f11699,t11699,c11699.box),(f11700,t11700,c11700.box),(f11701,t11701,c11701.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11610 : FifthStrict.CornerKernel.rawCheck f11610 t11610 c11610.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11610 : StrictCut c11610 := physical c11610 f11610 t11610 check11610
theorem check11617 : FifthStrict.CornerKernel.rawCheck f11617 t11617 c11617.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11617 : StrictCut c11617 := physical c11617 f11617 t11617 check11617
theorem check11621 : FifthStrict.CornerKernel.rawCheck f11621 t11621 c11621.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11621 : StrictCut c11621 := physical c11621 f11621 t11621 check11621
theorem check11625 : FifthStrict.CornerKernel.rawCheck f11625 t11625 c11625.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11625 : StrictCut c11625 := physical c11625 f11625 t11625 check11625
theorem check11651 : FifthStrict.CornerKernel.rawCheck f11651 t11651 c11651.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11651 : StrictCut c11651 := physical c11651 f11651 t11651 check11651
theorem check11660 : FifthStrict.CornerKernel.rawCheck f11660 t11660 c11660.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11660 : StrictCut c11660 := physical c11660 f11660 t11660 check11660
theorem check11662 : FifthStrict.CornerKernel.rawCheck f11662 t11662 c11662.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11662 : StrictCut c11662 := physical c11662 f11662 t11662 check11662
theorem check11678 : FifthStrict.CornerKernel.rawCheck f11678 t11678 c11678.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11678 : StrictCut c11678 := physical c11678 f11678 t11678 check11678
theorem check11680 : FifthStrict.CornerKernel.rawCheck f11680 t11680 c11680.box = true := check_of_batch batchCheckOK 8 rfl
theorem area11680 : StrictCut c11680 := physical c11680 f11680 t11680 check11680
theorem check11681 : FifthStrict.CornerKernel.rawCheck f11681 t11681 c11681.box = true := check_of_batch batchCheckOK 9 rfl
theorem area11681 : StrictCut c11681 := physical c11681 f11681 t11681 check11681
theorem check11683 : FifthStrict.CornerKernel.rawCheck f11683 t11683 c11683.box = true := check_of_batch batchCheckOK 10 rfl
theorem area11683 : StrictCut c11683 := physical c11683 f11683 t11683 check11683
theorem check11687 : FifthStrict.CornerKernel.rawCheck f11687 t11687 c11687.box = true := check_of_batch batchCheckOK 11 rfl
theorem area11687 : StrictCut c11687 := physical c11687 f11687 t11687 check11687
theorem check11688 : FifthStrict.CornerKernel.rawCheck f11688 t11688 c11688.box = true := check_of_batch batchCheckOK 12 rfl
theorem area11688 : StrictCut c11688 := physical c11688 f11688 t11688 check11688
theorem check11693 : FifthStrict.CornerKernel.rawCheck f11693 t11693 c11693.box = true := check_of_batch batchCheckOK 13 rfl
theorem area11693 : StrictCut c11693 := physical c11693 f11693 t11693 check11693
theorem check11698 : FifthStrict.CornerKernel.rawCheck f11698 t11698 c11698.box = true := check_of_batch batchCheckOK 14 rfl
theorem area11698 : StrictCut c11698 := physical c11698 f11698 t11698 check11698
theorem check11699 : FifthStrict.CornerKernel.rawCheck f11699 t11699 c11699.box = true := check_of_batch batchCheckOK 15 rfl
theorem area11699 : StrictCut c11699 := physical c11699 f11699 t11699 check11699
theorem check11700 : FifthStrict.CornerKernel.rawCheck f11700 t11700 c11700.box = true := check_of_batch batchCheckOK 16 rfl
theorem area11700 : StrictCut c11700 := physical c11700 f11700 t11700 check11700
theorem check11701 : FifthStrict.CornerKernel.rawCheck f11701 t11701 c11701.box = true := check_of_batch batchCheckOK 17 rfl
theorem area11701 : StrictCut c11701 := physical c11701 f11701 t11701 check11701
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11610
  · exact area11617
  · exact area11621
  · exact area11625
  · exact area11651
  · exact area11660
  · exact area11662
  · exact area11678
  · exact area11680
  · exact area11681
  · exact area11683
  · exact area11687
  · exact area11688
  · exact area11693
  · exact area11698
  · exact area11699
  · exact area11700
  · exact area11701
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0265
