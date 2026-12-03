import Cloud.Late.Part0768Holes
import Cloud.LateUnion.Core
import Dec03.CloudFourWeightedCorner0206
import Dec03.CloudFourWeightedCorner0639
import Dec03.CloudFourWeightedCorner0748
import Dec03.CloudFourWeightedCorner0788
open MoserWorm WormCoverage WormCoverage.TerminalCuts WormCoverage.GlobalData WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea FifthStrict.CloudGeometry
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace FifthStrict.CloudLateUnion
namespace P0768H060
def bank : List Cut := [⟨25437,[(71190887830720333,71232063598742005),(344604553604916212,344728080908981231),(3537118876014220,3597886077638097),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩,⟨25447,[(71190887830720333,71232063598742005),(344728080908981231,344769256677002903),(3537118876014220,3597886077638097),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩,⟨25498,[(71190887830720333,71232063598742005),(344769256677002903,344869090411386463),(3537118876014220,3597886077638097),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩,⟨25509,[(71232063598742005,71355590902807024),(344604553604916212,344869090411386463),(3537118876014220,3597886077638097),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩]
theorem bank_sound : Sound bank := (cons_ok (FifthStrict.CloudFourWeightedCorner0748.area25437) (cons_ok (FifthStrict.CloudFourWeightedCorner0206.area25447) (cons_ok (FifthStrict.CloudFourWeightedCorner0639.area25498) (cons_ok (FifthStrict.CloudFourWeightedCorner0788.area25509) nil_ok))))
def t0 : Program := .cut 0 (71232063598742005) (.hit 0) (.hit 3)
def t1 : Program := .cut 1 (344769256677002903) (.hit 1) (.hit 2)
def t2 : Program := .cut 0 (71232063598742005) t1 (.hit 3)
def t3 : Program := .cut 1 (344728080908981231) t0 t2
def t4 : Program := .cut 4 (-7334798065236749) t1 t1
def t5 : Program := .cut 0 (71232063598742005) t4 (.hit 3)
def t6 : Program := .cut 1 (344728080908981231) t0 t5
def t7 : Program := .cut 4 (-7399977137723148) t3 t6
def t8 : Program := .cut 4 (-7399977137723148) t0 t0
def t9 : Program := .cut 4 (-7399977137723148) t1 t1
def t10 : Program := .cut 0 (71232063598742005) t9 (.hit 3)
def t11 : Program := .cut 1 (344728080908981231) t8 t10
def t12 : Program := .cut 8 (-1076360310941549) t7 t11
def t13 : Program := .cut 6 (-9106757289762995) t1 t1
def t14 : Program := .cut 0 (71232063598742005) t13 (.hit 3)
def t15 : Program := .cut 1 (344728080908981231) t0 t14
def t16 : Program := .cut 8 (-1076360310941549) t15 t3
def t17 : Program := .cut 8 (-1614540466412324) t1 t1
def t18 : Program := .cut 4 (-7334798065236749) t1 t17
def t19 : Program := .cut 0 (71232063598742005) t18 (.hit 3)
def t20 : Program := .cut 1 (344728080908981231) t0 t19
def t21 : Program := .cut 4 (-7399977137723148) t16 t20
def t22 : Program := .cut 7 (-3417015353110497) t12 t21
def t23 : Program := .cut 0 (71232063598742005) (.hit 2) (.hit 3)
def t24 : Program := .cut 4 (-7334798065236749) t23 t23
def t25 : Program := .cut 4 (-7399977137723148) t23 t24
def t26 : Program := .cut 8 (-1614540466412324) t23 t23
def t27 : Program := .cut 4 (-7334798065236749) t23 t26
def t28 : Program := .cut 4 (-7399977137723148) t23 t27
def t29 : Program := .cut 7 (-3417015353110497) t24 t28
def t30 : Program := .cut 6 (-9106757289762995) t25 t29
def t31 : Program := .cut 4 (-7399977137723148) t23 t23
def t32 : Program := .cut 8 (-1076360310941549) t30 t31
def t33 : Program := .cut 1 (344857067785495492) t22 t32
def t34 : Program := .cut 8 (-1614540466412324) t1 t13
def t35 : Program := .cut 0 (71232063598742005) t34 (.hit 3)
def t36 : Program := .cut 1 (344728080908981231) t0 t35
def t37 : Program := .cut 7 (-3059658892542689) t1 t1
def t38 : Program := .cut 8 (-1614540466412324) t1 t37
def t39 : Program := .cut 4 (-7334798065236749) t17 t38
def t40 : Program := .cut 0 (71232063598742005) t39 (.hit 3)
def t41 : Program := .cut 1 (344728080908981231) t0 t40
def t42 : Program := .cut 4 (-7399977137723148) t36 t41
def t43 : Program := .cut 8 (-1076360310941549) t42 t11
def t44 : Program := .cut 6 (-9106757289762995) t23 t26
def t45 : Program := .cut 7 (-3059658892542689) t23 t23
def t46 : Program := .cut 8 (-1614540466412324) t23 t45
def t47 : Program := .cut 4 (-7334798065236749) t23 t46
def t48 : Program := .cut 4 (-7399977137723148) t44 t47
def t49 : Program := .cut 8 (-1076360310941549) t48 t31
def t50 : Program := .cut 1 (344857067785495492) t43 t49
def t51 : Program := .cut 7 (-3128784976958787) t33 t50
def t52 : Program := .cut 7 (-3399620991714099) t1 t1
def t53 : Program := .cut 4 (-7334798065236749) t1 t52
def t54 : Program := .cut 0 (71232063598742005) t53 (.hit 3)
def t55 : Program := .cut 4 (-7399977137723148) t2 t54
def t56 : Program := .cut 1 (344728080908981231) t8 t55
def t57 : Program := .cut 4 (-7334798065236749) t0 t0
def t58 : Program := .cut 4 (-7334798065236749) t2 t2
def t59 : Program := .cut 1 (344728080908981231) t57 t58
def t60 : Program := .cut 7 (-3059658892542689) t56 t59
def t61 : Program := .cut 7 (-3059658892542689) t25 t24
def t62 : Program := .cut 1 (344857067785495492) t60 t61
def t63 : Program := .cut 1 (344857067785495492) t3 t24
def t64 : Program := .cut 8 (-1076360310941549) t62 t63
def t65 : Program := .cut 6 (-8818526913611285) t51 t64
def t66 : Program := .cut 1 (344728080908981231) (.hit 0) t1
def t67 : Program := .cut 0 (71232063598742005) t66 (.hit 3)
def t68 : Program := .cut 4 (-7334798065236749) t3 t67
def t69 : Program := .cut 1 (344857067785495492) t68 t24
def t70 : Program := .cut 6 (-9014517604135471) t69 t69
def t71 : Program := .cut 6 (-8879972565267777) t69 t69
def t72 : Program := .cut 7 (-3399620991714099) t70 t71
def t73 : Program := .cut 1 (344857067785495492) t59 t24
def t74 : Program := .cut 8 (-1076360310941549) t72 t73
def t75 : Program := .cut 5 (-13938446066027803) t65 t74
theorem reaches : CloudLate.Reaches CloudLate.Part0768.hole60 :=
  applies bank bank_sound CloudLate.Part0768.hole60 t75 (by native_decide)
end P0768H060
end FifthStrict.CloudLateUnion
